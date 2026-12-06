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

def SG_WORDS : Nat := 1545
set_option maxRecDepth 100000 in
theorem SG_WORDS_eq : signCode.length = SG_WORDS := by decide
def SG_PC_start : BitVec 64 := 0x1000#64
def SG_PC_sign_hmsg_setup : BitVec 64 := 0x1084#64
def SG_PC_sign_hmsg_loop : BitVec 64 := 0x10b4#64
def SG_PC_sign_hmsg_next : BitVec 64 := 0x10e4#64
def SG_PC_sign_fail : BitVec 64 := 0x1100#64
def SG_PC_sign_reject : BitVec 64 := 0x110c#64
def SG_PC_sign_hmsg_ok : BitVec 64 := 0x112c#64
def SG_PC_sign_bgs_layer : BitVec 64 := 0x1180#64
def SG_PC_bo_l1 : BitVec 64 := 0x11d4#64
def SG_PC_bo_top : BitVec 64 := 0x11f0#64
def SG_PC_bo_leaf : BitVec 64 := 0x11f8#64
def SG_PC_sign_bgs_tau : BitVec 64 := 0x1210#64
def SG_PC_sbt_not_open : BitVec 64 := 0x1224#64
def SG_PC_sbl_swap_rcur : BitVec 64 := 0x1258#64
def SG_PC_sbl_next : BitVec 64 := 0x125c#64
def SG_PC_sign_u_level : BitVec 64 := 0x1274#64
def SG_PC_sign_u_pair : BitVec 64 := 0x12a4#64
def SG_PC_sign_u_merged : BitVec 64 := 0x1354#64
def SG_PC_sign_ht_loop : BitVec 64 := 0x1390#64
def SG_PC_sign_hwots_loop : BitVec 64 := 0x142c#64
def SG_PC_sign_hwots_ok : BitVec 64 := 0x146c#64
def SG_PC_init_tables : BitVec 64 := 0x14d0#64
def SG_PC_bgs_build_dp : BitVec 64 := 0x1558#64
def SG_PC_bdp_z : BitVec 64 := 0x1564#64
def SG_PC_bdp_m : BitVec 64 := 0x1590#64
def SG_PC_bdp_s : BitVec 64 := 0x15a0#64
def SG_PC_bdp_d : BitVec 64 := 0x15a8#64
def SG_PC_bdp_d_end : BitVec 64 := 0x15d4#64
def SG_PC_bgs_unrank : BitVec 64 := 0x15fc#64
def SG_PC_bu_j : BitVec 64 := 0x1620#64
def SG_PC_bu_d : BitVec 64 := 0x162c#64
def SG_PC_bu_found : BitVec 64 := 0x165c#64
def SG_PC_bgs_check_hmsg : BitVec 64 := 0x1678#64
def SG_PC_bch_fail : BitVec 64 := 0x1708#64
def SG_PC_bgs_extract_ranks : BitVec 64 := 0x1710#64
def SG_PC_ber_l0 : BitVec 64 := 0x1758#64
def SG_PC_ber_l1 : BitVec 64 := 0x1798#64
def SG_PC_ber_m : BitVec 64 := 0x17bc#64
def SG_PC_decode_wots : BitVec 64 := 0x17e4#64
def SG_PC_dw_lim_ok : BitVec 64 := 0x1828#64
def SG_PC_dw_red : BitVec 64 := 0x183c#64
def SG_PC_dw_red_ns : BitVec 64 := 0x1848#64
def SG_PC_dw_red_done : BitVec 64 := 0x1850#64
def SG_PC_dw_loop0 : BitVec 64 := 0x1884#64
def SG_PC_dw_n0 : BitVec 64 := 0x18a0#64
def SG_PC_dw_loop1 : BitVec 64 := 0x18b4#64
def SG_PC_dw_n1 : BitVec 64 := 0x18d0#64
def SG_PC_dw_fail : BitVec 64 := 0x18fc#64
def SG_PC_run_chain : BitVec 64 := 0x1904#64
def SG_PC_rc_loop : BitVec 64 := 0x1938#64
def SG_PC_rc_red : BitVec 64 := 0x197c#64
def SG_PC_rc_done : BitVec 64 := 0x19a0#64
def SG_PC_hout_red : BitVec 64 := 0x19a4#64
def SG_PC_write_sig_node : BitVec 64 := 0x19e0#64
def SG_PC_read_sig_node : BitVec 64 := 0x19fc#64
def SG_PC_bgs_edge_guard : BitVec 64 := 0x1a18#64
def SG_PC_beg_full : BitVec 64 := 0x1a80#64
def SG_PC_bgs_build_owner : BitVec 64 := 0x1a9c#64
def SG_PC_bbo_leaf : BitVec 64 := 0x1ac4#64
def SG_PC_bbo_odd : BitVec 64 := 0x1b54#64
def SG_PC_bbo_seed_ok : BitVec 64 := 0x1b64#64
def SG_PC_bbo_lg_call : BitVec 64 := 0x1bb0#64
def SG_PC_bbo_lf_done : BitVec 64 := 0x1c44#64
def SG_PC_bbo_climb : BitVec 64 := 0x1c4c#64
def SG_PC_bbo_no_sib : BitVec 64 := 0x1c78#64
def SG_PC_bbo_l_call : BitVec 64 := 0x1ce8#64
def SG_PC_bbo_r_call : BitVec 64 := 0x1d60#64
def SG_PC_bbo_push : BitVec 64 := 0x1e00#64
def SG_PC_ht_build_tree : BitVec 64 := 0x1e48#64
def SG_PC_hbt_leaf_loop : BitVec 64 := 0x1e70#64
def SG_PC_hbt_chain_loop : BitVec 64 := 0x1e90#64
def SG_PC_hbt_odd : BitVec 64 := 0x1f28#64
def SG_PC_hbt_seed_ok : BitVec 64 := 0x1f38#64
def SG_PC_hbt_ci_done : BitVec 64 := 0x1f94#64
def SG_PC_hbt_full_chain : BitVec 64 := 0x1fc4#64
def SG_PC_hbt_chain_done : BitVec 64 := 0x1fd0#64
def SG_PC_hbt_wl : BitVec 64 := 0x2004#64
def SG_PC_hbt_cp : BitVec 64 := 0x203c#64
def SG_PC_hbt_zp : BitVec 64 := 0x2068#64
def SG_PC_hbt_zp_done : BitVec 64 := 0x2074#64
def SG_PC_hbt_zero_leaf : BitVec 64 := 0x2094#64
def SG_PC_hbt_leaf_ready : BitVec 64 := 0x20a0#64
def SG_PC_hbt_climb : BitVec 64 := 0x20a8#64
def SG_PC_hbt_no_auth : BitVec 64 := 0x20c4#64
def SG_PC_hbt_merge : BitVec 64 := 0x20f0#64
def SG_PC_hbt_mhash : BitVec 64 := 0x2144#64
def SG_PC_hbt_mh_go : BitVec 64 := 0x216c#64
def SG_PC_hbt_next_leaf : BitVec 64 := 0x21e4#64
def SG_PC_hbt_tree_done : BitVec 64 := 0x21ec#64
def SG_PC_muladd_limbs : BitVec 64 := 0x2208#64
def SG_PC_mal_loop : BitVec 64 := 0x2214#64
def SG_PC_put_bits : BitVec 64 := 0x2238#64
def SG_PC_pack_sig : BitVec 64 := 0x2288#64
def SG_PC_ps_z : BitVec 64 := 0x229c#64
def SG_PC_ps_hor : BitVec 64 := 0x22b0#64
def SG_PC_ps_hor_next : BitVec 64 := 0x22f8#64
def SG_PC_ps_ctr : BitVec 64 := 0x2304#64
def SG_PC_ps_cp_l : BitVec 64 := 0x2338#64
def SG_PC_ps_raw : BitVec 64 := 0x2364#64
def SG_PC_ps_raw_r : BitVec 64 := 0x23ac#64
def SG_PC_ps_raw_next : BitVec 64 := 0x23c0#64
def SG_PC_ps_out : BitVec 64 := 0x23d8#64
def SG_PC_memo_hmsg : BitVec 64 := 0x23fc#64
def SG_PC_mh_bad : BitVec 64 := 0x245c#64
def SG_PC_mh_ret : BitVec 64 := 0x2460#64
def SG_PC_memo_reject : BitVec 64 := 0x2468#64
def SG_PC_mr_do_mark : BitVec 64 := 0x247c#64
def SG_PC_mr_no_mark : BitVec 64 := 0x249c#64
def SG_PC_mr_inc : BitVec 64 := 0x24b0#64
def SG_PC_hbt_pad_leaf : BitVec 64 := 0x24bc#64
def SG_PC_hpl_zero : BitVec 64 := 0x254c#64
-- gate-carry stubs (appended, `msign`)
def SG_PC_gx : BitVec 64 := 0x2560#64
def SG_PC_gtree : BitVec 64 := 0x25a8#64
def SG_PC_gcp : BitVec 64 := 0x25b8#64
def SG_PC_gl3 : BitVec 64 := 0x2618#64
def SG_PC_gcpk : BitVec 64 := 0x2640#64
def SG_PC_ttab : BitVec 64 := 0x2670#64
def SG_PC_gleaft : BitVec 64 := 0x2780#64

def SG_IDX_start : Nat := 0
def SG_LEN_start : Nat := 308
def SG_CODE_start : List (BitVec 32) := (signCode.drop 0).take 308
set_option maxRecDepth 100000 in
theorem codeAt_SG_start : CodeAt signImage SG_PC_start SG_CODE_start :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_start.toNat - 0x1000) / 4)).take SG_CODE_start.length = SG_CODE_start
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_init_tables : Nat := 308
def SG_LEN_init_tables : Nat := 34
def SG_CODE_init_tables : List (BitVec 32) := (signCode.drop 308).take 34
set_option maxRecDepth 100000 in
theorem codeAt_SG_init_tables : CodeAt signImage SG_PC_init_tables SG_CODE_init_tables :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_init_tables.toNat - 0x1000) / 4)).take SG_CODE_init_tables.length = SG_CODE_init_tables
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_build_dp : Nat := 342
def SG_LEN_bgs_build_dp : Nat := 41
def SG_CODE_bgs_build_dp : List (BitVec 32) := (signCode.drop 342).take 41
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_build_dp : CodeAt signImage SG_PC_bgs_build_dp SG_CODE_bgs_build_dp :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_build_dp.toNat - 0x1000) / 4)).take SG_CODE_bgs_build_dp.length = SG_CODE_bgs_build_dp
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_unrank : Nat := 383
def SG_LEN_bgs_unrank : Nat := 31
def SG_CODE_bgs_unrank : List (BitVec 32) := (signCode.drop 383).take 31
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_unrank : CodeAt signImage SG_PC_bgs_unrank SG_CODE_bgs_unrank :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_unrank.toNat - 0x1000) / 4)).take SG_CODE_bgs_unrank.length = SG_CODE_bgs_unrank
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_check_hmsg : Nat := 414
def SG_LEN_bgs_check_hmsg : Nat := 38
def SG_CODE_bgs_check_hmsg : List (BitVec 32) := (signCode.drop 414).take 38
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_check_hmsg : CodeAt signImage SG_PC_bgs_check_hmsg SG_CODE_bgs_check_hmsg :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_check_hmsg.toNat - 0x1000) / 4)).take SG_CODE_bgs_check_hmsg.length = SG_CODE_bgs_check_hmsg
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_extract_ranks : Nat := 452
def SG_LEN_bgs_extract_ranks : Nat := 53
def SG_CODE_bgs_extract_ranks : List (BitVec 32) := (signCode.drop 452).take 53
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_extract_ranks : CodeAt signImage SG_PC_bgs_extract_ranks SG_CODE_bgs_extract_ranks :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_extract_ranks.toNat - 0x1000) / 4)).take SG_CODE_bgs_extract_ranks.length = SG_CODE_bgs_extract_ranks
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_decode_wots : Nat := 505
def SG_LEN_decode_wots : Nat := 72
def SG_CODE_decode_wots : List (BitVec 32) := (signCode.drop 505).take 72
set_option maxRecDepth 100000 in
theorem codeAt_SG_decode_wots : CodeAt signImage SG_PC_decode_wots SG_CODE_decode_wots :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_decode_wots.toNat - 0x1000) / 4)).take SG_CODE_decode_wots.length = SG_CODE_decode_wots
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_run_chain : Nat := 577
def SG_LEN_run_chain : Nat := 40
def SG_CODE_run_chain : List (BitVec 32) := (signCode.drop 577).take 40
set_option maxRecDepth 100000 in
theorem codeAt_SG_run_chain : CodeAt signImage SG_PC_run_chain SG_CODE_run_chain :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_run_chain.toNat - 0x1000) / 4)).take SG_CODE_run_chain.length = SG_CODE_run_chain
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_hout_red : Nat := 617
def SG_LEN_hout_red : Nat := 15
def SG_CODE_hout_red : List (BitVec 32) := (signCode.drop 617).take 15
set_option maxRecDepth 100000 in
theorem codeAt_SG_hout_red : CodeAt signImage SG_PC_hout_red SG_CODE_hout_red :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_hout_red.toNat - 0x1000) / 4)).take SG_CODE_hout_red.length = SG_CODE_hout_red
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_write_sig_node : Nat := 632
def SG_LEN_write_sig_node : Nat := 7
def SG_CODE_write_sig_node : List (BitVec 32) := (signCode.drop 632).take 7
set_option maxRecDepth 100000 in
theorem codeAt_SG_write_sig_node : CodeAt signImage SG_PC_write_sig_node SG_CODE_write_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_write_sig_node.toNat - 0x1000) / 4)).take SG_CODE_write_sig_node.length = SG_CODE_write_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_read_sig_node : Nat := 639
def SG_LEN_read_sig_node : Nat := 7
def SG_CODE_read_sig_node : List (BitVec 32) := (signCode.drop 639).take 7
set_option maxRecDepth 100000 in
theorem codeAt_SG_read_sig_node : CodeAt signImage SG_PC_read_sig_node SG_CODE_read_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_read_sig_node.toNat - 0x1000) / 4)).take SG_CODE_read_sig_node.length = SG_CODE_read_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_edge_guard : Nat := 646
def SG_LEN_bgs_edge_guard : Nat := 33
def SG_CODE_bgs_edge_guard : List (BitVec 32) := (signCode.drop 646).take 33
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_edge_guard : CodeAt signImage SG_PC_bgs_edge_guard SG_CODE_bgs_edge_guard :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_edge_guard.toNat - 0x1000) / 4)).take SG_CODE_bgs_edge_guard.length = SG_CODE_bgs_edge_guard
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_build_owner : Nat := 679
def SG_LEN_bgs_build_owner : Nat := 235
def SG_CODE_bgs_build_owner : List (BitVec 32) := (signCode.drop 679).take 235
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_build_owner : CodeAt signImage SG_PC_bgs_build_owner SG_CODE_bgs_build_owner :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_build_owner.toNat - 0x1000) / 4)).take SG_CODE_bgs_build_owner.length = SG_CODE_bgs_build_owner
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_ht_build_tree : Nat := 914
def SG_LEN_ht_build_tree : Nat := 240
def SG_CODE_ht_build_tree : List (BitVec 32) := (signCode.drop 914).take 240
set_option maxRecDepth 100000 in
theorem codeAt_SG_ht_build_tree : CodeAt signImage SG_PC_ht_build_tree SG_CODE_ht_build_tree :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_ht_build_tree.toNat - 0x1000) / 4)).take SG_CODE_ht_build_tree.length = SG_CODE_ht_build_tree
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_muladd_limbs : Nat := 1154
def SG_LEN_muladd_limbs : Nat := 12
def SG_CODE_muladd_limbs : List (BitVec 32) := (signCode.drop 1154).take 12
set_option maxRecDepth 100000 in
theorem codeAt_SG_muladd_limbs : CodeAt signImage SG_PC_muladd_limbs SG_CODE_muladd_limbs :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_muladd_limbs.toNat - 0x1000) / 4)).take SG_CODE_muladd_limbs.length = SG_CODE_muladd_limbs
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_put_bits : Nat := 1166
def SG_LEN_put_bits : Nat := 20
def SG_CODE_put_bits : List (BitVec 32) := (signCode.drop 1166).take 20
set_option maxRecDepth 100000 in
theorem codeAt_SG_put_bits : CodeAt signImage SG_PC_put_bits SG_CODE_put_bits :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_put_bits.toNat - 0x1000) / 4)).take SG_CODE_put_bits.length = SG_CODE_put_bits
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_pack_sig : Nat := 1186
def SG_LEN_pack_sig : Nat := 93
def SG_CODE_pack_sig : List (BitVec 32) := (signCode.drop 1186).take 93
set_option maxRecDepth 100000 in
theorem codeAt_SG_pack_sig : CodeAt signImage SG_PC_pack_sig SG_CODE_pack_sig :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_pack_sig.toNat - 0x1000) / 4)).take SG_CODE_pack_sig.length = SG_CODE_pack_sig
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_memo_hmsg : Nat := 1279
def SG_LEN_memo_hmsg : Nat := 48
def SG_CODE_memo_hmsg : List (BitVec 32) := (signCode.drop 1279).take 48
set_option maxRecDepth 100000 in
theorem codeAt_SG_memo_hmsg : CodeAt signImage SG_PC_memo_hmsg SG_CODE_memo_hmsg :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_memo_hmsg.toNat - 0x1000) / 4)).take SG_CODE_memo_hmsg.length = SG_CODE_memo_hmsg
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_hbt_pad_leaf : Nat := 1327
def SG_LEN_hbt_pad_leaf : Nat := 41
def SG_CODE_hbt_pad_leaf : List (BitVec 32) := (signCode.drop 1327).take 41
set_option maxRecDepth 100000 in
theorem codeAt_SG_hbt_pad_leaf : CodeAt signImage SG_PC_hbt_pad_leaf SG_CODE_hbt_pad_leaf :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_hbt_pad_leaf.toNat - 0x1000) / 4)).take SG_CODE_hbt_pad_leaf.length = SG_CODE_hbt_pad_leaf
      from rfl) ▸ List.take_prefix _ _⟩

def SG_BB_start_0 : Nat × Nat := (0, 1)  -- call @ +0
def SG_BB_start_1 : Nat × Nat := (1, 1)  -- call @ +1
def SG_BB_start_2 : Nat × Nat := (2, 21)  -- straight @ +2
def SG_BB_start_3 : Nat × Nat := (23, 1)  -- ecall @ +23
def SG_BB_start_4 : Nat × Nat := (24, 9)  -- straight @ +24
def SG_BB_start_5 : Nat × Nat := (33, 12)  -- branch-terminated @ +33
def SG_BB_start_6 : Nat × Nat := (45, 9)  -- straight @ +45
def SG_BB_start_7 : Nat × Nat := (54, 1)  -- ecall @ +54
def SG_BB_start_8 : Nat × Nat := (55, 1)  -- call @ +55
def SG_BB_start_9 : Nat × Nat := (56, 1)  -- branch-terminated @ +56
def SG_BB_start_10 : Nat × Nat := (57, 7)  -- branch-terminated @ +57
def SG_BB_start_11 : Nat × Nat := (64, 2)  -- straight @ +64
def SG_BB_start_12 : Nat × Nat := (66, 1)  -- ecall @ +66
def SG_BB_start_13 : Nat × Nat := (67, 7)  -- straight @ +67
def SG_BB_start_14 : Nat × Nat := (74, 1)  -- j @ +74
def SG_BB_start_15 : Nat × Nat := (75, 1)  -- call @ +75
def SG_BB_start_16 : Nat × Nat := (76, 10)  -- straight @ +76
def SG_BB_start_17 : Nat × Nat := (86, 1)  -- call @ +86
def SG_BB_start_18 : Nat × Nat := (87, 9)  -- straight @ +87
def SG_BB_start_19 : Nat × Nat := (96, 5)  -- straight @ +96
def SG_BB_start_20 : Nat × Nat := (101, 1)  -- call @ +101
def SG_BB_start_21 : Nat × Nat := (102, 1)  -- branch-terminated @ +102
def SG_BB_start_22 : Nat × Nat := (103, 2)  -- branch-terminated @ +103
def SG_BB_start_23 : Nat × Nat := (105, 11)  -- straight @ +105
def SG_BB_start_24 : Nat × Nat := (116, 1)  -- j @ +116
def SG_BB_start_25 : Nat × Nat := (117, 6)  -- straight @ +117
def SG_BB_start_26 : Nat × Nat := (123, 1)  -- j @ +123
def SG_BB_start_27 : Nat × Nat := (124, 2)  -- straight @ +124
def SG_BB_start_28 : Nat × Nat := (126, 6)  -- straight @ +126
def SG_BB_start_29 : Nat × Nat := (132, 4)  -- branch-terminated @ +132
def SG_BB_start_30 : Nat × Nat := (136, 1)  -- straight @ +136
def SG_BB_start_31 : Nat × Nat := (137, 1)  -- call @ +137
def SG_BB_start_32 : Nat × Nat := (138, 7)  -- branch-terminated @ +138
def SG_BB_start_33 : Nat × Nat := (145, 3)  -- branch-terminated @ +145
def SG_BB_start_34 : Nat × Nat := (148, 1)  -- straight @ +148
def SG_BB_start_35 : Nat × Nat := (149, 1)  -- j @ +149
def SG_BB_start_36 : Nat × Nat := (150, 1)  -- straight @ +150
def SG_BB_start_37 : Nat × Nat := (151, 3)  -- branch-terminated @ +151
def SG_BB_start_38 : Nat × Nat := (154, 3)  -- straight @ +154
def SG_BB_start_39 : Nat × Nat := (157, 7)  -- straight @ +157
def SG_BB_start_40 : Nat × Nat := (164, 1)  -- call @ +164
def SG_BB_start_41 : Nat × Nat := (165, 2)  -- branch-terminated @ +165
def SG_BB_start_42 : Nat × Nat := (167, 2)  -- straight @ +167
def SG_BB_start_43 : Nat × Nat := (169, 31)  -- straight @ +169
def SG_BB_start_44 : Nat × Nat := (200, 1)  -- ecall @ +200
def SG_BB_start_45 : Nat × Nat := (201, 1)  -- straight @ +201
def SG_BB_start_46 : Nat × Nat := (202, 1)  -- call @ +202
def SG_BB_start_47 : Nat × Nat := (203, 7)  -- branch-terminated @ +203
def SG_BB_start_48 : Nat × Nat := (210, 2)  -- straight @ +210
def SG_BB_start_49 : Nat × Nat := (212, 1)  -- j @ +212
def SG_BB_start_50 : Nat × Nat := (213, 15)  -- straight @ +213
def SG_BB_start_51 : Nat × Nat := (228, 39)  -- straight @ +228
def SG_BB_start_52 : Nat × Nat := (267, 9)  -- straight @ +267
def SG_BB_start_53 : Nat × Nat := (276, 1)  -- ecall @ +276
def SG_BB_start_54 : Nat × Nat := (277, 1)  -- straight @ +277
def SG_BB_start_55 : Nat × Nat := (278, 1)  -- call @ +278
def SG_BB_start_56 : Nat × Nat := (279, 1)  -- branch-terminated @ +279
def SG_BB_start_57 : Nat × Nat := (280, 2)  -- branch-terminated @ +280
def SG_BB_start_58 : Nat × Nat := (282, 1)  -- j @ +282
def SG_BB_start_59 : Nat × Nat := (283, 16)  -- straight @ +283
def SG_BB_start_60 : Nat × Nat := (299, 1)  -- call @ +299
def SG_BB_start_61 : Nat × Nat := (300, 4)  -- branch-terminated @ +300
def SG_BB_start_62 : Nat × Nat := (304, 1)  -- call @ +304
def SG_BB_start_63 : Nat × Nat := (305, 2)  -- straight @ +305
def SG_BB_start_64 : Nat × Nat := (307, 1)  -- ecall @ +307
def SG_BB_init_tables_0 : Nat × Nat := (308, 4)  -- straight @ +0
def SG_BB_init_tables_1 : Nat × Nat := (312, 2)  -- branch-terminated @ +4
def SG_BB_init_tables_2 : Nat × Nat := (314, 8)  -- jump-terminated @ +6
def SG_BB_init_tables_3 : Nat × Nat := (322, 19)  -- straight @ +14
def SG_BB_init_tables_4 : Nat × Nat := (341, 1)  -- ret @ +33
def SG_BB_bgs_build_dp_0 : Nat × Nat := (342, 3)  -- straight @ +0
def SG_BB_bgs_build_dp_1 : Nat × Nat := (345, 4)  -- branch-terminated @ +3
def SG_BB_bgs_build_dp_2 : Nat × Nat := (349, 7)  -- straight @ +7
def SG_BB_bgs_build_dp_3 : Nat × Nat := (356, 4)  -- straight @ +14
def SG_BB_bgs_build_dp_4 : Nat × Nat := (360, 2)  -- straight @ +18
def SG_BB_bgs_build_dp_5 : Nat × Nat := (362, 10)  -- branch-terminated @ +20
def SG_BB_bgs_build_dp_6 : Nat × Nat := (372, 1)  -- branch-terminated @ +30
def SG_BB_bgs_build_dp_7 : Nat × Nat := (373, 7)  -- branch-terminated @ +31
def SG_BB_bgs_build_dp_8 : Nat × Nat := (380, 2)  -- branch-terminated @ +38
def SG_BB_bgs_build_dp_9 : Nat × Nat := (382, 1)  -- ret @ +40
def SG_BB_bgs_unrank_0 : Nat × Nat := (383, 9)  -- straight @ +0
def SG_BB_bgs_unrank_1 : Nat × Nat := (392, 3)  -- straight @ +9
def SG_BB_bgs_unrank_2 : Nat × Nat := (395, 9)  -- branch-terminated @ +12
def SG_BB_bgs_unrank_3 : Nat × Nat := (404, 2)  -- straight @ +21
def SG_BB_bgs_unrank_4 : Nat × Nat := (406, 1)  -- j @ +23
def SG_BB_bgs_unrank_5 : Nat × Nat := (407, 5)  -- branch-terminated @ +24
def SG_BB_bgs_unrank_6 : Nat × Nat := (412, 1)  -- straight @ +29
def SG_BB_bgs_unrank_7 : Nat × Nat := (413, 1)  -- ret @ +30
def SG_BB_bgs_check_hmsg_0 : Nat × Nat := (414, 12)  -- branch-terminated @ +0
def SG_BB_bgs_check_hmsg_1 : Nat × Nat := (426, 4)  -- branch-terminated @ +12
def SG_BB_bgs_check_hmsg_2 : Nat × Nat := (430, 10)  -- branch-terminated @ +16
def SG_BB_bgs_check_hmsg_3 : Nat × Nat := (440, 8)  -- branch-terminated @ +26
def SG_BB_bgs_check_hmsg_4 : Nat × Nat := (448, 1)  -- straight @ +34
def SG_BB_bgs_check_hmsg_5 : Nat × Nat := (449, 1)  -- ret @ +35
def SG_BB_bgs_check_hmsg_6 : Nat × Nat := (450, 1)  -- straight @ +36
def SG_BB_bgs_check_hmsg_7 : Nat × Nat := (451, 1)  -- ret @ +37
def SG_BB_bgs_extract_ranks_0 : Nat × Nat := (452, 18)  -- straight @ +0
def SG_BB_bgs_extract_ranks_1 : Nat × Nat := (470, 7)  -- branch-terminated @ +18
def SG_BB_bgs_extract_ranks_2 : Nat × Nat := (477, 9)  -- straight @ +25
def SG_BB_bgs_extract_ranks_3 : Nat × Nat := (486, 7)  -- branch-terminated @ +34
def SG_BB_bgs_extract_ranks_4 : Nat × Nat := (493, 2)  -- straight @ +41
def SG_BB_bgs_extract_ranks_5 : Nat × Nat := (495, 9)  -- branch-terminated @ +43
def SG_BB_bgs_extract_ranks_6 : Nat × Nat := (504, 1)  -- ret @ +52
def SG_BB_decode_wots_0 : Nat × Nat := (505, 9)  -- branch-terminated @ +0
def SG_BB_decode_wots_1 : Nat × Nat := (514, 5)  -- branch-terminated @ +9
def SG_BB_decode_wots_2 : Nat × Nat := (519, 1)  -- branch-terminated @ +14
def SG_BB_decode_wots_3 : Nat × Nat := (520, 2)  -- branch-terminated @ +15
def SG_BB_decode_wots_4 : Nat × Nat := (522, 5)  -- branch-terminated @ +17
def SG_BB_decode_wots_5 : Nat × Nat := (527, 2)  -- branch-terminated @ +22
def SG_BB_decode_wots_6 : Nat × Nat := (529, 1)  -- straight @ +24
def SG_BB_decode_wots_7 : Nat × Nat := (530, 2)  -- branch-terminated @ +25
def SG_BB_decode_wots_8 : Nat × Nat := (532, 13)  -- straight @ +27
def SG_BB_decode_wots_9 : Nat × Nat := (545, 5)  -- branch-terminated @ +40
def SG_BB_decode_wots_10 : Nat × Nat := (550, 2)  -- straight @ +45
def SG_BB_decode_wots_11 : Nat × Nat := (552, 3)  -- branch-terminated @ +47
def SG_BB_decode_wots_12 : Nat × Nat := (555, 2)  -- straight @ +50
def SG_BB_decode_wots_13 : Nat × Nat := (557, 5)  -- branch-terminated @ +52
def SG_BB_decode_wots_14 : Nat × Nat := (562, 2)  -- straight @ +57
def SG_BB_decode_wots_15 : Nat × Nat := (564, 3)  -- branch-terminated @ +59
def SG_BB_decode_wots_16 : Nat × Nat := (567, 1)  -- branch-terminated @ +62
def SG_BB_decode_wots_17 : Nat × Nat := (568, 2)  -- branch-terminated @ +63
def SG_BB_decode_wots_18 : Nat × Nat := (570, 4)  -- straight @ +65
def SG_BB_decode_wots_19 : Nat × Nat := (574, 1)  -- ret @ +69
def SG_BB_decode_wots_20 : Nat × Nat := (575, 1)  -- straight @ +70
def SG_BB_decode_wots_21 : Nat × Nat := (576, 1)  -- ret @ +71
def SG_BB_run_chain_0 : Nat × Nat := (577, 1)  -- branch-terminated @ +0
def SG_BB_run_chain_1 : Nat × Nat := (578, 12)  -- straight @ +1
def SG_BB_run_chain_2 : Nat × Nat := (590, 10)  -- straight @ +13
def SG_BB_run_chain_3 : Nat × Nat := (600, 1)  -- ecall @ +23
def SG_BB_run_chain_4 : Nat × Nat := (601, 5)  -- branch-terminated @ +24
def SG_BB_run_chain_5 : Nat × Nat := (606, 1)  -- straight @ +29
def SG_BB_run_chain_6 : Nat × Nat := (607, 9)  -- branch-terminated @ +30
def SG_BB_run_chain_7 : Nat × Nat := (616, 1)  -- ret @ +39
def SG_BB_hout_red_0 : Nat × Nat := (617, 14)  -- straight @ +0
def SG_BB_hout_red_1 : Nat × Nat := (631, 1)  -- ret @ +14
def SG_BB_write_sig_node_0 : Nat × Nat := (632, 6)  -- straight @ +0
def SG_BB_write_sig_node_1 : Nat × Nat := (638, 1)  -- ret @ +6
def SG_BB_read_sig_node_0 : Nat × Nat := (639, 6)  -- straight @ +0
def SG_BB_read_sig_node_1 : Nat × Nat := (645, 1)  -- ret @ +6
def SG_BB_bgs_edge_guard_0 : Nat × Nat := (646, 6)  -- branch-terminated @ +0
def SG_BB_bgs_edge_guard_1 : Nat × Nat := (652, 8)  -- straight @ +6
def SG_BB_bgs_edge_guard_2 : Nat × Nat := (660, 1)  -- call @ +14
def SG_BB_bgs_edge_guard_3 : Nat × Nat := (661, 1)  -- straight @ +15
def SG_BB_bgs_edge_guard_4 : Nat × Nat := (662, 1)  -- call @ +16
def SG_BB_bgs_edge_guard_5 : Nat × Nat := (663, 5)  -- straight @ +17
def SG_BB_bgs_edge_guard_6 : Nat × Nat := (668, 1)  -- call @ +22
def SG_BB_bgs_edge_guard_7 : Nat × Nat := (669, 2)  -- straight @ +23
def SG_BB_bgs_edge_guard_8 : Nat × Nat := (671, 1)  -- ret @ +25
def SG_BB_bgs_edge_guard_9 : Nat × Nat := (672, 3)  -- straight @ +26
def SG_BB_bgs_edge_guard_10 : Nat × Nat := (675, 1)  -- call @ +29
def SG_BB_bgs_edge_guard_11 : Nat × Nat := (676, 2)  -- straight @ +30
def SG_BB_bgs_edge_guard_12 : Nat × Nat := (678, 1)  -- ret @ +32
def SG_BB_bgs_build_owner_0 : Nat × Nat := (679, 10)  -- straight @ +0
def SG_BB_bgs_build_owner_1 : Nat × Nat := (689, 2)  -- branch-terminated @ +10
def SG_BB_bgs_build_owner_2 : Nat × Nat := (691, 22)  -- straight @ +12
def SG_BB_bgs_build_owner_3 : Nat × Nat := (713, 1)  -- ecall @ +34
def SG_BB_bgs_build_owner_4 : Nat × Nat := (714, 10)  -- straight @ +35
def SG_BB_bgs_build_owner_5 : Nat × Nat := (724, 1)  -- j @ +45
def SG_BB_bgs_build_owner_6 : Nat × Nat := (725, 4)  -- straight @ +46
def SG_BB_bgs_build_owner_7 : Nat × Nat := (729, 15)  -- branch-terminated @ +50
def SG_BB_bgs_build_owner_8 : Nat × Nat := (744, 4)  -- straight @ +65
def SG_BB_bgs_build_owner_9 : Nat × Nat := (748, 1)  -- call @ +69
def SG_BB_bgs_build_owner_10 : Nat × Nat := (749, 1)  -- branch-terminated @ +70
def SG_BB_bgs_build_owner_11 : Nat × Nat := (750, 32)  -- straight @ +71
def SG_BB_bgs_build_owner_12 : Nat × Nat := (782, 1)  -- ecall @ +103
def SG_BB_bgs_build_owner_13 : Nat × Nat := (783, 1)  -- straight @ +104
def SG_BB_bgs_build_owner_14 : Nat × Nat := (784, 1)  -- call @ +105
def SG_BB_bgs_build_owner_15 : Nat × Nat := (785, 2)  -- straight @ +106
def SG_BB_bgs_build_owner_16 : Nat × Nat := (787, 2)  -- branch-terminated @ +108
def SG_BB_bgs_build_owner_17 : Nat × Nat := (789, 7)  -- branch-terminated @ +110
def SG_BB_bgs_build_owner_18 : Nat × Nat := (796, 2)  -- straight @ +117
def SG_BB_bgs_build_owner_19 : Nat × Nat := (798, 23)  -- branch-terminated @ +119
def SG_BB_bgs_build_owner_20 : Nat × Nat := (821, 5)  -- straight @ +142
def SG_BB_bgs_build_owner_21 : Nat × Nat := (826, 1)  -- call @ +147
def SG_BB_bgs_build_owner_22 : Nat × Nat := (827, 24)  -- branch-terminated @ +148
def SG_BB_bgs_build_owner_23 : Nat × Nat := (851, 5)  -- straight @ +172
def SG_BB_bgs_build_owner_24 : Nat × Nat := (856, 1)  -- call @ +177
def SG_BB_bgs_build_owner_25 : Nat × Nat := (857, 33)  -- straight @ +178
def SG_BB_bgs_build_owner_26 : Nat × Nat := (890, 1)  -- ecall @ +211
def SG_BB_bgs_build_owner_27 : Nat × Nat := (891, 2)  -- straight @ +212
def SG_BB_bgs_build_owner_28 : Nat × Nat := (893, 1)  -- call @ +214
def SG_BB_bgs_build_owner_29 : Nat × Nat := (894, 1)  -- straight @ +215
def SG_BB_bgs_build_owner_30 : Nat × Nat := (895, 1)  -- j @ +216
def SG_BB_bgs_build_owner_31 : Nat × Nat := (896, 9)  -- branch-terminated @ +217
def SG_BB_bgs_build_owner_32 : Nat × Nat := (905, 8)  -- straight @ +226
def SG_BB_bgs_build_owner_33 : Nat × Nat := (913, 1)  -- ret @ +234
def SG_BB_ht_build_tree_0 : Nat × Nat := (914, 10)  -- straight @ +0
def SG_BB_ht_build_tree_1 : Nat × Nat := (924, 6)  -- branch-terminated @ +10
def SG_BB_ht_build_tree_2 : Nat × Nat := (930, 2)  -- straight @ +16
def SG_BB_ht_build_tree_3 : Nat × Nat := (932, 2)  -- branch-terminated @ +18
def SG_BB_ht_build_tree_4 : Nat × Nat := (934, 24)  -- straight @ +20
def SG_BB_ht_build_tree_5 : Nat × Nat := (958, 1)  -- ecall @ +44
def SG_BB_ht_build_tree_6 : Nat × Nat := (959, 10)  -- straight @ +45
def SG_BB_ht_build_tree_7 : Nat × Nat := (969, 1)  -- j @ +55
def SG_BB_ht_build_tree_8 : Nat × Nat := (970, 4)  -- straight @ +56
def SG_BB_ht_build_tree_9 : Nat × Nat := (974, 8)  -- branch-terminated @ +60
def SG_BB_ht_build_tree_10 : Nat × Nat := (982, 7)  -- straight @ +68
def SG_BB_ht_build_tree_11 : Nat × Nat := (989, 1)  -- call @ +75
def SG_BB_ht_build_tree_12 : Nat × Nat := (990, 4)  -- branch-terminated @ +76
def SG_BB_ht_build_tree_13 : Nat × Nat := (994, 3)  -- straight @ +80
def SG_BB_ht_build_tree_14 : Nat × Nat := (997, 1)  -- call @ +83
def SG_BB_ht_build_tree_15 : Nat × Nat := (998, 2)  -- branch-terminated @ +84
def SG_BB_ht_build_tree_16 : Nat × Nat := (1000, 7)  -- straight @ +86
def SG_BB_ht_build_tree_17 : Nat × Nat := (1007, 1)  -- call @ +93
def SG_BB_ht_build_tree_18 : Nat × Nat := (1008, 1)  -- j @ +94
def SG_BB_ht_build_tree_19 : Nat × Nat := (1009, 2)  -- straight @ +95
def SG_BB_ht_build_tree_20 : Nat × Nat := (1011, 1)  -- call @ +97
def SG_BB_ht_build_tree_21 : Nat × Nat := (1012, 10)  -- branch-terminated @ +98
def SG_BB_ht_build_tree_22 : Nat × Nat := (1022, 1)  -- branch-terminated @ +108
def SG_BB_ht_build_tree_23 : Nat × Nat := (1023, 2)  -- branch-terminated @ +109
def SG_BB_ht_build_tree_24 : Nat × Nat := (1025, 14)  -- straight @ +111
def SG_BB_ht_build_tree_25 : Nat × Nat := (1039, 6)  -- branch-terminated @ +125
def SG_BB_ht_build_tree_26 : Nat × Nat := (1045, 5)  -- branch-terminated @ +131
def SG_BB_ht_build_tree_27 : Nat × Nat := (1050, 3)  -- branch-terminated @ +136
def SG_BB_ht_build_tree_28 : Nat × Nat := (1053, 4)  -- straight @ +139
def SG_BB_ht_build_tree_29 : Nat × Nat := (1057, 1)  -- ecall @ +143
def SG_BB_ht_build_tree_30 : Nat × Nat := (1058, 1)  -- straight @ +144
def SG_BB_ht_build_tree_31 : Nat × Nat := (1059, 1)  -- call @ +145
def SG_BB_ht_build_tree_32 : Nat × Nat := (1060, 1)  -- j @ +146
def SG_BB_ht_build_tree_33 : Nat × Nat := (1061, 3)  -- straight @ +147
def SG_BB_ht_build_tree_34 : Nat × Nat := (1064, 2)  -- straight @ +150
def SG_BB_ht_build_tree_35 : Nat × Nat := (1066, 1)  -- branch-terminated @ +152
def SG_BB_ht_build_tree_36 : Nat × Nat := (1067, 1)  -- branch-terminated @ +153
def SG_BB_ht_build_tree_37 : Nat × Nat := (1068, 3)  -- branch-terminated @ +154
def SG_BB_ht_build_tree_38 : Nat × Nat := (1071, 1)  -- straight @ +157
def SG_BB_ht_build_tree_39 : Nat × Nat := (1072, 1)  -- call @ +158
def SG_BB_ht_build_tree_40 : Nat × Nat := (1073, 1)  -- branch-terminated @ +159
def SG_BB_ht_build_tree_41 : Nat × Nat := (1074, 2)  -- branch-terminated @ +160
def SG_BB_ht_build_tree_42 : Nat × Nat := (1076, 7)  -- straight @ +162
def SG_BB_ht_build_tree_43 : Nat × Nat := (1083, 1)  -- j @ +169
def SG_BB_ht_build_tree_44 : Nat × Nat := (1084, 10)  -- branch-terminated @ +170
def SG_BB_ht_build_tree_45 : Nat × Nat := (1094, 2)  -- branch-terminated @ +180
def SG_BB_ht_build_tree_46 : Nat × Nat := (1096, 8)  -- straight @ +182
def SG_BB_ht_build_tree_47 : Nat × Nat := (1104, 1)  -- j @ +190
def SG_BB_ht_build_tree_48 : Nat × Nat := (1105, 2)  -- branch-terminated @ +191
def SG_BB_ht_build_tree_49 : Nat × Nat := (1107, 3)  -- branch-terminated @ +193
def SG_BB_ht_build_tree_50 : Nat × Nat := (1110, 4)  -- straight @ +196
def SG_BB_ht_build_tree_51 : Nat × Nat := (1114, 1)  -- j @ +200
def SG_BB_ht_build_tree_52 : Nat × Nat := (1115, 25)  -- straight @ +201
def SG_BB_ht_build_tree_53 : Nat × Nat := (1140, 1)  -- ecall @ +226
def SG_BB_ht_build_tree_54 : Nat × Nat := (1141, 1)  -- straight @ +227
def SG_BB_ht_build_tree_55 : Nat × Nat := (1142, 1)  -- call @ +228
def SG_BB_ht_build_tree_56 : Nat × Nat := (1143, 1)  -- straight @ +229
def SG_BB_ht_build_tree_57 : Nat × Nat := (1144, 1)  -- j @ +230
def SG_BB_ht_build_tree_58 : Nat × Nat := (1145, 2)  -- branch-terminated @ +231
def SG_BB_ht_build_tree_59 : Nat × Nat := (1147, 6)  -- straight @ +233
def SG_BB_ht_build_tree_60 : Nat × Nat := (1153, 1)  -- ret @ +239
def SG_BB_muladd_limbs_0 : Nat × Nat := (1154, 3)  -- straight @ +0
def SG_BB_muladd_limbs_1 : Nat × Nat := (1157, 8)  -- branch-terminated @ +3
def SG_BB_muladd_limbs_2 : Nat × Nat := (1165, 1)  -- ret @ +11
def SG_BB_put_bits_0 : Nat × Nat := (1166, 19)  -- straight @ +0
def SG_BB_put_bits_1 : Nat × Nat := (1185, 1)  -- ret @ +19
def SG_BB_pack_sig_0 : Nat × Nat := (1186, 5)  -- straight @ +0
def SG_BB_pack_sig_1 : Nat × Nat := (1191, 4)  -- branch-terminated @ +5
def SG_BB_pack_sig_2 : Nat × Nat := (1195, 1)  -- straight @ +9
def SG_BB_pack_sig_3 : Nat × Nat := (1196, 2)  -- branch-terminated @ +10
def SG_BB_pack_sig_4 : Nat × Nat := (1198, 1)  -- straight @ +12
def SG_BB_pack_sig_5 : Nat × Nat := (1199, 1)  -- call @ +13
def SG_BB_pack_sig_6 : Nat × Nat := (1200, 13)  -- straight @ +14
def SG_BB_pack_sig_7 : Nat × Nat := (1213, 1)  -- call @ +27
def SG_BB_pack_sig_8 : Nat × Nat := (1214, 2)  -- branch-terminated @ +28
def SG_BB_pack_sig_9 : Nat × Nat := (1216, 1)  -- straight @ +30
def SG_BB_pack_sig_10 : Nat × Nat := (1217, 6)  -- straight @ +31
def SG_BB_pack_sig_11 : Nat × Nat := (1223, 1)  -- call @ +37
def SG_BB_pack_sig_12 : Nat × Nat := (1224, 2)  -- branch-terminated @ +38
def SG_BB_pack_sig_13 : Nat × Nat := (1226, 4)  -- straight @ +40
def SG_BB_pack_sig_14 : Nat × Nat := (1230, 6)  -- branch-terminated @ +44
def SG_BB_pack_sig_15 : Nat × Nat := (1236, 5)  -- straight @ +50
def SG_BB_pack_sig_16 : Nat × Nat := (1241, 1)  -- straight @ +55
def SG_BB_pack_sig_17 : Nat × Nat := (1242, 1)  -- call @ +56
def SG_BB_pack_sig_18 : Nat × Nat := (1243, 3)  -- straight @ +57
def SG_BB_pack_sig_19 : Nat × Nat := (1246, 1)  -- call @ +60
def SG_BB_pack_sig_20 : Nat × Nat := (1247, 2)  -- branch-terminated @ +61
def SG_BB_pack_sig_21 : Nat × Nat := (1249, 6)  -- straight @ +63
def SG_BB_pack_sig_22 : Nat × Nat := (1255, 1)  -- call @ +69
def SG_BB_pack_sig_23 : Nat × Nat := (1256, 2)  -- straight @ +70
def SG_BB_pack_sig_24 : Nat × Nat := (1258, 1)  -- j @ +72
def SG_BB_pack_sig_25 : Nat × Nat := (1259, 3)  -- straight @ +73
def SG_BB_pack_sig_26 : Nat × Nat := (1262, 1)  -- call @ +76
def SG_BB_pack_sig_27 : Nat × Nat := (1263, 1)  -- straight @ +77
def SG_BB_pack_sig_28 : Nat × Nat := (1264, 2)  -- branch-terminated @ +78
def SG_BB_pack_sig_29 : Nat × Nat := (1266, 4)  -- straight @ +80
def SG_BB_pack_sig_30 : Nat × Nat := (1270, 6)  -- branch-terminated @ +84
def SG_BB_pack_sig_31 : Nat × Nat := (1276, 2)  -- straight @ +90
def SG_BB_pack_sig_32 : Nat × Nat := (1278, 1)  -- ret @ +92
def SG_BB_memo_hmsg_0 : Nat × Nat := (1279, 1)  -- straight @ +0
def SG_BB_memo_hmsg_1 : Nat × Nat := (1280, 1)  -- call @ +1
def SG_BB_memo_hmsg_2 : Nat × Nat := (1281, 1)  -- branch-terminated @ +2
def SG_BB_memo_hmsg_3 : Nat × Nat := (1282, 12)  -- branch-terminated @ +3
def SG_BB_memo_hmsg_4 : Nat × Nat := (1294, 9)  -- branch-terminated @ +15
def SG_BB_memo_hmsg_5 : Nat × Nat := (1303, 1)  -- straight @ +24
def SG_BB_memo_hmsg_6 : Nat × Nat := (1304, 1)  -- straight @ +25
def SG_BB_memo_hmsg_7 : Nat × Nat := (1305, 1)  -- ret @ +26
def SG_BB_memo_hmsg_8 : Nat × Nat := (1306, 2)  -- branch-terminated @ +27
def SG_BB_memo_hmsg_9 : Nat × Nat := (1308, 2)  -- branch-terminated @ +29
def SG_BB_memo_hmsg_10 : Nat × Nat := (1310, 1)  -- straight @ +31
def SG_BB_memo_hmsg_11 : Nat × Nat := (1311, 8)  -- straight @ +32
def SG_BB_memo_hmsg_12 : Nat × Nat := (1319, 4)  -- branch-terminated @ +40
def SG_BB_memo_hmsg_13 : Nat × Nat := (1323, 1)  -- j @ +44
def SG_BB_memo_hmsg_14 : Nat × Nat := (1324, 2)  -- straight @ +45
def SG_BB_memo_hmsg_15 : Nat × Nat := (1326, 1)  -- j @ +47
def SG_BB_hbt_pad_leaf_0 : Nat × Nat := (1327, 21)  -- straight @ +0
def SG_BB_hbt_pad_leaf_1 : Nat × Nat := (1348, 1)  -- ecall @ +21
def SG_BB_hbt_pad_leaf_2 : Nat × Nat := (1349, 14)  -- straight @ +22
def SG_BB_hbt_pad_leaf_3 : Nat × Nat := (1363, 3)  -- branch-terminated @ +36
def SG_BB_hbt_pad_leaf_4 : Nat × Nat := (1366, 1)  -- straight @ +39
def SG_BB_hbt_pad_leaf_5 : Nat × Nat := (1367, 1)  -- j @ +40

def SG_CALL_start_init_tables : Nat := 0
def SG_CALLPC_start_init_tables : BitVec 64 := 0x1000#64
def SG_CALL_start_bgs_build_dp : Nat := 1
def SG_CALLPC_start_bgs_build_dp : BitVec 64 := 0x1004#64
def SG_CALL_start_memo_hmsg : Nat := 55
def SG_CALLPC_start_memo_hmsg : BitVec 64 := 0x10dc#64
def SG_CALL_start_bgs_extract_ranks : Nat := 75
def SG_CALLPC_start_bgs_extract_ranks : BitVec 64 := 0x112c#64
def SG_CALL_start_write_sig_node_1 : Nat := 86
def SG_CALLPC_start_write_sig_node_1 : BitVec 64 := 0x1158#64
def SG_CALL_start_bgs_unrank : Nat := 101
def SG_CALLPC_start_bgs_unrank : BitVec 64 := 0x1194#64
def SG_CALL_start_bgs_build_owner : Nat := 137
def SG_CALLPC_start_bgs_build_owner : BitVec 64 := 0x1224#64
def SG_CALL_start_write_sig_node_2 : Nat := 164
def SG_CALLPC_start_write_sig_node_2 : BitVec 64 := 0x1290#64
def SG_CALL_start_hout_red : Nat := 202
def SG_CALLPC_start_hout_red : BitVec 64 := 0x1328#64
def SG_CALL_start_decode_wots : Nat := 278
def SG_CALLPC_start_decode_wots : BitVec 64 := 0x1458#64
def SG_CALL_start_ht_build_tree : Nat := 299
def SG_CALLPC_start_ht_build_tree : BitVec 64 := 0x14ac#64
def SG_CALL_start_pack_sig : Nat := 304
def SG_CALLPC_start_pack_sig : BitVec 64 := 0x14c0#64
def SG_CALL_bgs_edge_guard_run_chain_1 : Nat := 660
def SG_CALLPC_bgs_edge_guard_run_chain_1 : BitVec 64 := 0x1a50#64
def SG_CALL_bgs_edge_guard_write_sig_node : Nat := 662
def SG_CALLPC_bgs_edge_guard_write_sig_node : BitVec 64 := 0x1a58#64
def SG_CALL_bgs_edge_guard_run_chain_2 : Nat := 668
def SG_CALLPC_bgs_edge_guard_run_chain_2 : BitVec 64 := 0x1a70#64
def SG_CALL_bgs_edge_guard_run_chain_3 : Nat := 675
def SG_CALLPC_bgs_edge_guard_run_chain_3 : BitVec 64 := 0x1a8c#64
def SG_CALL_bgs_build_owner_bgs_edge_guard_1 : Nat := 748
def SG_CALLPC_bgs_build_owner_bgs_edge_guard_1 : BitVec 64 := 0x1bb0#64
def SG_CALL_bgs_build_owner_hout_red_1 : Nat := 784
def SG_CALLPC_bgs_build_owner_hout_red_1 : BitVec 64 := 0x1c40#64
def SG_CALL_bgs_build_owner_bgs_edge_guard_2 : Nat := 826
def SG_CALLPC_bgs_build_owner_bgs_edge_guard_2 : BitVec 64 := 0x1ce8#64
def SG_CALL_bgs_build_owner_bgs_edge_guard_3 : Nat := 856
def SG_CALLPC_bgs_build_owner_bgs_edge_guard_3 : BitVec 64 := 0x1d60#64
def SG_CALL_bgs_build_owner_hout_red_2 : Nat := 893
def SG_CALLPC_bgs_build_owner_hout_red_2 : BitVec 64 := 0x1df4#64
def SG_CALL_ht_build_tree_run_chain_1 : Nat := 989
def SG_CALLPC_ht_build_tree_run_chain_1 : BitVec 64 := 0x1f74#64
def SG_CALL_ht_build_tree_write_sig_node_1 : Nat := 997
def SG_CALLPC_ht_build_tree_write_sig_node_1 : BitVec 64 := 0x1f94#64
def SG_CALL_ht_build_tree_run_chain_2 : Nat := 1007
def SG_CALLPC_ht_build_tree_run_chain_2 : BitVec 64 := 0x1fbc#64
def SG_CALL_ht_build_tree_run_chain_3 : Nat := 1011
def SG_CALLPC_ht_build_tree_run_chain_3 : BitVec 64 := 0x1fcc#64
def SG_CALL_ht_build_tree_hout_red_1 : Nat := 1059
def SG_CALLPC_ht_build_tree_hout_red_1 : BitVec 64 := 0x208c#64
def SG_CALL_ht_build_tree_write_sig_node_2 : Nat := 1072
def SG_CALLPC_ht_build_tree_write_sig_node_2 : BitVec 64 := 0x20c0#64
def SG_CALL_ht_build_tree_hout_red_2 : Nat := 1142
def SG_CALLPC_ht_build_tree_hout_red_2 : BitVec 64 := 0x21d8#64
def SG_CALL_pack_sig_read_sig_node_1 : Nat := 1199
def SG_CALLPC_pack_sig_read_sig_node_1 : BitVec 64 := 0x22bc#64
def SG_CALL_pack_sig_muladd_limbs_1 : Nat := 1213
def SG_CALLPC_pack_sig_muladd_limbs_1 : BitVec 64 := 0x22f4#64
def SG_CALL_pack_sig_muladd_limbs_2 : Nat := 1223
def SG_CALLPC_pack_sig_muladd_limbs_2 : BitVec 64 := 0x231c#64
def SG_CALL_pack_sig_read_sig_node_2 : Nat := 1242
def SG_CALLPC_pack_sig_read_sig_node_2 : BitVec 64 := 0x2368#64
def SG_CALL_pack_sig_put_bits_1 : Nat := 1246
def SG_CALLPC_pack_sig_put_bits_1 : BitVec 64 := 0x2378#64
def SG_CALL_pack_sig_put_bits_2 : Nat := 1255
def SG_CALLPC_pack_sig_put_bits_2 : BitVec 64 := 0x239c#64
def SG_CALL_pack_sig_put_bits_3 : Nat := 1262
def SG_CALLPC_pack_sig_put_bits_3 : BitVec 64 := 0x23b8#64
def SG_CALL_memo_hmsg_bgs_check_hmsg : Nat := 1280
def SG_CALLPC_memo_hmsg_bgs_check_hmsg : BitVec 64 := 0x2400#64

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
theorem SG_PC_ber_l0_eq_images : SG_PC_ber_l0 = Images.SG_PC_ber_l0 := rfl
theorem SG_PC_ber_l1_eq_images : SG_PC_ber_l1 = Images.SG_PC_ber_l1 := rfl
theorem SG_PC_ber_m_eq_images : SG_PC_ber_m = Images.SG_PC_ber_m := rfl
theorem SG_PC_decode_wots_eq_images : SG_PC_decode_wots = Images.SG_PC_decode_wots := rfl
theorem SG_PC_dw_lim_ok_eq_images : SG_PC_dw_lim_ok = Images.SG_PC_dw_lim_ok := rfl
theorem SG_PC_dw_red_eq_images : SG_PC_dw_red = Images.SG_PC_dw_red := rfl
theorem SG_PC_dw_red_ns_eq_images : SG_PC_dw_red_ns = Images.SG_PC_dw_red_ns := rfl
theorem SG_PC_dw_red_done_eq_images : SG_PC_dw_red_done = Images.SG_PC_dw_red_done := rfl
theorem SG_PC_dw_loop0_eq_images : SG_PC_dw_loop0 = Images.SG_PC_dw_loop0 := rfl
theorem SG_PC_dw_n0_eq_images : SG_PC_dw_n0 = Images.SG_PC_dw_n0 := rfl
theorem SG_PC_dw_loop1_eq_images : SG_PC_dw_loop1 = Images.SG_PC_dw_loop1 := rfl
theorem SG_PC_dw_n1_eq_images : SG_PC_dw_n1 = Images.SG_PC_dw_n1 := rfl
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
theorem SG_PC_bbo_l_call_eq_images : SG_PC_bbo_l_call = Images.SG_PC_bbo_l_call := rfl
theorem SG_PC_bbo_r_call_eq_images : SG_PC_bbo_r_call = Images.SG_PC_bbo_r_call := rfl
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

def VR_WORDS : Nat := 1062
set_option maxRecDepth 100000 in
theorem VR_WORDS_eq : verifyCode.length = VR_WORDS := by decide
def VR_PC_start : BitVec 64 := 0x1000#64
def VR_PC_ver_bgs_layer : BitVec 64 := 0x1094#64
def VR_PC_bo_l1 : BitVec 64 := 0x10e4#64
def VR_PC_bo_top : BitVec 64 := 0x10fc#64
def VR_PC_bo_leaf : BitVec 64 := 0x1100#64
def VR_PC_ver_bgs_climb_init : BitVec 64 := 0x11dc#64
def VR_PC_ver_bgs_climb : BitVec 64 := 0x11e4#64
def VR_PC_vbc_odd : BitVec 64 := 0x12b4#64
def VR_PC_vbc_node_ecall : BitVec 64 := 0x12cc#64
def VR_PC_ver_u_loop : BitVec 64 := 0x1354#64
def VR_PC_vu_do_h : BitVec 64 := 0x137c#64
def VR_PC_vu_odd : BitVec 64 := 0x13a4#64
def VR_PC_vu_ecall : BitVec 64 := 0x13bc#64
def VR_PC_ver_ht_init : BitVec 64 := 0x1420#64
def VR_PC_ver_ht_loop : BitVec 64 := 0x1424#64
def VR_PC_ver_ht_retry : BitVec 64 := 0x1550#64
def VR_PC_ver_fail : BitVec 64 := 0x1578#64
def VR_PC_init_tables : BitVec 64 := 0x1584#64
def VR_PC_bgs_build_dp : BitVec 64 := 0x160c#64
def VR_PC_bdp_z : BitVec 64 := 0x1618#64
def VR_PC_bdp_m : BitVec 64 := 0x1644#64
def VR_PC_bdp_s : BitVec 64 := 0x1654#64
def VR_PC_bdp_d : BitVec 64 := 0x165c#64
def VR_PC_bdp_d_end : BitVec 64 := 0x1688#64
def VR_PC_bgs_unrank : BitVec 64 := 0x16b0#64
def VR_PC_bu_j : BitVec 64 := 0x16d4#64
def VR_PC_bu_d : BitVec 64 := 0x16e0#64
def VR_PC_bu_found : BitVec 64 := 0x1710#64
def VR_PC_bgs_check_hmsg : BitVec 64 := 0x172c#64
def VR_PC_bch_fail : BitVec 64 := 0x17bc#64
def VR_PC_bgs_extract_ranks : BitVec 64 := 0x17c4#64
def VR_PC_ber_l0 : BitVec 64 := 0x180c#64
def VR_PC_ber_l1 : BitVec 64 := 0x184c#64
def VR_PC_ber_m : BitVec 64 := 0x1870#64
def VR_PC_decode_wots : BitVec 64 := 0x1898#64
def VR_PC_dw_lim_ok : BitVec 64 := 0x18dc#64
def VR_PC_dw_red : BitVec 64 := 0x18f0#64
def VR_PC_dw_red_ns : BitVec 64 := 0x18fc#64
def VR_PC_dw_red_done : BitVec 64 := 0x1904#64
def VR_PC_dw_loop0 : BitVec 64 := 0x1938#64
def VR_PC_dw_n0 : BitVec 64 := 0x1954#64
def VR_PC_dw_loop1 : BitVec 64 := 0x1968#64
def VR_PC_dw_n1 : BitVec 64 := 0x1984#64
def VR_PC_dw_fail : BitVec 64 := 0x19b0#64
def VR_PC_run_chain : BitVec 64 := 0x19b8#64
def VR_PC_rc_loop : BitVec 64 := 0x19ec#64
def VR_PC_rc_red : BitVec 64 := 0x1a30#64
def VR_PC_rc_done : BitVec 64 := 0x1a54#64
def VR_PC_hout_red : BitVec 64 := 0x1a58#64
def VR_PC_write_sig_node : BitVec 64 := 0x1a94#64
def VR_PC_read_sig_node : BitVec 64 := 0x1ab0#64
def VR_PC_ht_ver_tree : BitVec 64 := 0x1acc#64
def VR_PC_hvt_chain : BitVec 64 := 0x1ae8#64
def VR_PC_hvt_rsn_ok : BitVec 64 := 0x1b04#64
def VR_PC_hvt_cp : BitVec 64 := 0x1b98#64
def VR_PC_hvt_z : BitVec 64 := 0x1bc4#64
def VR_PC_hvt_z_done : BitVec 64 := 0x1bd0#64
def VR_PC_hvt_auth : BitVec 64 := 0x1bf4#64
def VR_PC_hvt_do_h : BitVec 64 := 0x1c24#64
def VR_PC_hvt_odd : BitVec 64 := 0x1c4c#64
def VR_PC_hvt_h_ecall : BitVec 64 := 0x1c64#64
def VR_PC_hvt_done : BitVec 64 := 0x1cc4#64
def VR_PC_store_child : BitVec 64 := 0x1cd8#64
def VR_PC_sc_odd : BitVec 64 := 0x1d00#64
def VR_PC_get_bits : BitVec 64 := 0x1d1c#64
def VR_PC_divmod_limbs : BitVec 64 := 0x1d58#64
def VR_PC_dml_loop : BitVec 64 := 0x1d68#64
def VR_PC_unpack_sig : BitVec 64 := 0x1d94#64
def VR_PC_us_cp_l : BitVec 64 := 0x1dc0#64
def VR_PC_us_ctr : BitVec 64 := 0x1df4#64
def VR_PC_us_s1_c4 : BitVec 64 := 0x1e28#64
def VR_PC_us_s1_d4 : BitVec 64 := 0x1e3c#64
def VR_PC_us_wh_c5 : BitVec 64 := 0x1e70#64
def VR_PC_us_wh_d5 : BitVec 64 := 0x1e84#64
def VR_PC_us_zchk : BitVec 64 := 0x1ec4#64
def VR_PC_us_raw : BitVec 64 := 0x1ef0#64
def VR_PC_us_raw_r : BitVec 64 := 0x1f4c#64
def VR_PC_us_raw_write : BitVec 64 := 0x1f64#64
def VR_PC_us_fail : BitVec 64 := 0x1f7c#64
def VR_PC_us_ret : BitVec 64 := 0x1f80#64

def VR_IDX_start : Nat := 0
def VR_LEN_start : Nat := 353
def VR_CODE_start : List (BitVec 32) := (verifyCode.drop 0).take 353
set_option maxRecDepth 100000 in
theorem codeAt_VR_start : CodeAt verifyImage VR_PC_start VR_CODE_start :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_start.toNat - 0x1000) / 4)).take VR_CODE_start.length = VR_CODE_start
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_init_tables : Nat := 353
def VR_LEN_init_tables : Nat := 34
def VR_CODE_init_tables : List (BitVec 32) := (verifyCode.drop 353).take 34
set_option maxRecDepth 100000 in
theorem codeAt_VR_init_tables : CodeAt verifyImage VR_PC_init_tables VR_CODE_init_tables :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_init_tables.toNat - 0x1000) / 4)).take VR_CODE_init_tables.length = VR_CODE_init_tables
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_build_dp : Nat := 387
def VR_LEN_bgs_build_dp : Nat := 41
def VR_CODE_bgs_build_dp : List (BitVec 32) := (verifyCode.drop 387).take 41
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_build_dp : CodeAt verifyImage VR_PC_bgs_build_dp VR_CODE_bgs_build_dp :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_build_dp.toNat - 0x1000) / 4)).take VR_CODE_bgs_build_dp.length = VR_CODE_bgs_build_dp
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_unrank : Nat := 428
def VR_LEN_bgs_unrank : Nat := 31
def VR_CODE_bgs_unrank : List (BitVec 32) := (verifyCode.drop 428).take 31
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_unrank : CodeAt verifyImage VR_PC_bgs_unrank VR_CODE_bgs_unrank :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_unrank.toNat - 0x1000) / 4)).take VR_CODE_bgs_unrank.length = VR_CODE_bgs_unrank
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_check_hmsg : Nat := 459
def VR_LEN_bgs_check_hmsg : Nat := 38
def VR_CODE_bgs_check_hmsg : List (BitVec 32) := (verifyCode.drop 459).take 38
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_check_hmsg : CodeAt verifyImage VR_PC_bgs_check_hmsg VR_CODE_bgs_check_hmsg :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_check_hmsg.toNat - 0x1000) / 4)).take VR_CODE_bgs_check_hmsg.length = VR_CODE_bgs_check_hmsg
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_extract_ranks : Nat := 497
def VR_LEN_bgs_extract_ranks : Nat := 53
def VR_CODE_bgs_extract_ranks : List (BitVec 32) := (verifyCode.drop 497).take 53
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_extract_ranks : CodeAt verifyImage VR_PC_bgs_extract_ranks VR_CODE_bgs_extract_ranks :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_extract_ranks.toNat - 0x1000) / 4)).take VR_CODE_bgs_extract_ranks.length = VR_CODE_bgs_extract_ranks
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_decode_wots : Nat := 550
def VR_LEN_decode_wots : Nat := 72
def VR_CODE_decode_wots : List (BitVec 32) := (verifyCode.drop 550).take 72
set_option maxRecDepth 100000 in
theorem codeAt_VR_decode_wots : CodeAt verifyImage VR_PC_decode_wots VR_CODE_decode_wots :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_decode_wots.toNat - 0x1000) / 4)).take VR_CODE_decode_wots.length = VR_CODE_decode_wots
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_run_chain : Nat := 622
def VR_LEN_run_chain : Nat := 40
def VR_CODE_run_chain : List (BitVec 32) := (verifyCode.drop 622).take 40
set_option maxRecDepth 100000 in
theorem codeAt_VR_run_chain : CodeAt verifyImage VR_PC_run_chain VR_CODE_run_chain :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_run_chain.toNat - 0x1000) / 4)).take VR_CODE_run_chain.length = VR_CODE_run_chain
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_hout_red : Nat := 662
def VR_LEN_hout_red : Nat := 15
def VR_CODE_hout_red : List (BitVec 32) := (verifyCode.drop 662).take 15
set_option maxRecDepth 100000 in
theorem codeAt_VR_hout_red : CodeAt verifyImage VR_PC_hout_red VR_CODE_hout_red :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_hout_red.toNat - 0x1000) / 4)).take VR_CODE_hout_red.length = VR_CODE_hout_red
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_write_sig_node : Nat := 677
def VR_LEN_write_sig_node : Nat := 7
def VR_CODE_write_sig_node : List (BitVec 32) := (verifyCode.drop 677).take 7
set_option maxRecDepth 100000 in
theorem codeAt_VR_write_sig_node : CodeAt verifyImage VR_PC_write_sig_node VR_CODE_write_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_write_sig_node.toNat - 0x1000) / 4)).take VR_CODE_write_sig_node.length = VR_CODE_write_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_read_sig_node : Nat := 684
def VR_LEN_read_sig_node : Nat := 7
def VR_CODE_read_sig_node : List (BitVec 32) := (verifyCode.drop 684).take 7
set_option maxRecDepth 100000 in
theorem codeAt_VR_read_sig_node : CodeAt verifyImage VR_PC_read_sig_node VR_CODE_read_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_read_sig_node.toNat - 0x1000) / 4)).take VR_CODE_read_sig_node.length = VR_CODE_read_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_ht_ver_tree : Nat := 691
def VR_LEN_ht_ver_tree : Nat := 131
def VR_CODE_ht_ver_tree : List (BitVec 32) := (verifyCode.drop 691).take 131
set_option maxRecDepth 100000 in
theorem codeAt_VR_ht_ver_tree : CodeAt verifyImage VR_PC_ht_ver_tree VR_CODE_ht_ver_tree :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_ht_ver_tree.toNat - 0x1000) / 4)).take VR_CODE_ht_ver_tree.length = VR_CODE_ht_ver_tree
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_store_child : Nat := 822
def VR_LEN_store_child : Nat := 17
def VR_CODE_store_child : List (BitVec 32) := (verifyCode.drop 822).take 17
set_option maxRecDepth 100000 in
theorem codeAt_VR_store_child : CodeAt verifyImage VR_PC_store_child VR_CODE_store_child :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_store_child.toNat - 0x1000) / 4)).take VR_CODE_store_child.length = VR_CODE_store_child
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_get_bits : Nat := 839
def VR_LEN_get_bits : Nat := 15
def VR_CODE_get_bits : List (BitVec 32) := (verifyCode.drop 839).take 15
set_option maxRecDepth 100000 in
theorem codeAt_VR_get_bits : CodeAt verifyImage VR_PC_get_bits VR_CODE_get_bits :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_get_bits.toNat - 0x1000) / 4)).take VR_CODE_get_bits.length = VR_CODE_get_bits
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_divmod_limbs : Nat := 854
def VR_LEN_divmod_limbs : Nat := 15
def VR_CODE_divmod_limbs : List (BitVec 32) := (verifyCode.drop 854).take 15
set_option maxRecDepth 100000 in
theorem codeAt_VR_divmod_limbs : CodeAt verifyImage VR_PC_divmod_limbs VR_CODE_divmod_limbs :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_divmod_limbs.toNat - 0x1000) / 4)).take VR_CODE_divmod_limbs.length = VR_CODE_divmod_limbs
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_unpack_sig : Nat := 869
def VR_LEN_unpack_sig : Nat := 126
def VR_CODE_unpack_sig : List (BitVec 32) := (verifyCode.drop 869).take 126
set_option maxRecDepth 100000 in
theorem codeAt_VR_unpack_sig : CodeAt verifyImage VR_PC_unpack_sig VR_CODE_unpack_sig :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_unpack_sig.toNat - 0x1000) / 4)).take VR_CODE_unpack_sig.length = VR_CODE_unpack_sig
      from rfl) ▸ List.take_prefix _ _⟩

def VR_BB_start_0 : Nat × Nat := (0, 1)  -- call @ +0
def VR_BB_start_1 : Nat × Nat := (1, 1)  -- call @ +1
def VR_BB_start_2 : Nat × Nat := (2, 1)  -- call @ +2
def VR_BB_start_3 : Nat × Nat := (3, 1)  -- branch-terminated @ +3
def VR_BB_start_4 : Nat × Nat := (4, 1)  -- straight @ +4
def VR_BB_start_5 : Nat × Nat := (5, 1)  -- call @ +5
def VR_BB_start_6 : Nat × Nat := (6, 20)  -- straight @ +6
def VR_BB_start_7 : Nat × Nat := (26, 1)  -- ecall @ +26
def VR_BB_start_8 : Nat × Nat := (27, 1)  -- call @ +27
def VR_BB_start_9 : Nat × Nat := (28, 1)  -- branch-terminated @ +28
def VR_BB_start_10 : Nat × Nat := (29, 1)  -- call @ +29
def VR_BB_start_11 : Nat × Nat := (30, 7)  -- straight @ +30
def VR_BB_start_12 : Nat × Nat := (37, 5)  -- straight @ +37
def VR_BB_start_13 : Nat × Nat := (42, 1)  -- call @ +42
def VR_BB_start_14 : Nat × Nat := (43, 1)  -- branch-terminated @ +43
def VR_BB_start_15 : Nat × Nat := (44, 2)  -- branch-terminated @ +44
def VR_BB_start_16 : Nat × Nat := (46, 10)  -- straight @ +46
def VR_BB_start_17 : Nat × Nat := (56, 1)  -- j @ +56
def VR_BB_start_18 : Nat × Nat := (57, 5)  -- straight @ +57
def VR_BB_start_19 : Nat × Nat := (62, 1)  -- j @ +62
def VR_BB_start_20 : Nat × Nat := (63, 1)  -- straight @ +63
def VR_BB_start_21 : Nat × Nat := (64, 8)  -- straight @ +64
def VR_BB_start_22 : Nat × Nat := (72, 1)  -- call @ +72
def VR_BB_start_23 : Nat × Nat := (73, 17)  -- straight @ +73
def VR_BB_start_24 : Nat × Nat := (90, 1)  -- call @ +90
def VR_BB_start_25 : Nat × Nat := (91, 2)  -- branch-terminated @ +91
def VR_BB_start_26 : Nat × Nat := (93, 23)  -- straight @ +93
def VR_BB_start_27 : Nat × Nat := (116, 1)  -- ecall @ +116
def VR_BB_start_28 : Nat × Nat := (117, 1)  -- straight @ +117
def VR_BB_start_29 : Nat × Nat := (118, 1)  -- call @ +118
def VR_BB_start_30 : Nat × Nat := (119, 2)  -- straight @ +119
def VR_BB_start_31 : Nat × Nat := (121, 16)  -- straight @ +121
def VR_BB_start_32 : Nat × Nat := (137, 1)  -- call @ +137
def VR_BB_start_33 : Nat × Nat := (138, 4)  -- straight @ +138
def VR_BB_start_34 : Nat × Nat := (142, 1)  -- call @ +142
def VR_BB_start_35 : Nat × Nat := (143, 19)  -- straight @ +143
def VR_BB_start_36 : Nat × Nat := (162, 1)  -- call @ +162
def VR_BB_start_37 : Nat × Nat := (163, 3)  -- branch-terminated @ +163
def VR_BB_start_38 : Nat × Nat := (166, 6)  -- straight @ +166
def VR_BB_start_39 : Nat × Nat := (172, 1)  -- j @ +172
def VR_BB_start_40 : Nat × Nat := (173, 6)  -- straight @ +173
def VR_BB_start_41 : Nat × Nat := (179, 19)  -- straight @ +179
def VR_BB_start_42 : Nat × Nat := (198, 1)  -- ecall @ +198
def VR_BB_start_43 : Nat × Nat := (199, 2)  -- straight @ +199
def VR_BB_start_44 : Nat × Nat := (201, 1)  -- call @ +201
def VR_BB_start_45 : Nat × Nat := (202, 3)  -- branch-terminated @ +202
def VR_BB_start_46 : Nat × Nat := (205, 6)  -- branch-terminated @ +205
def VR_BB_start_47 : Nat × Nat := (211, 2)  -- straight @ +211
def VR_BB_start_48 : Nat × Nat := (213, 1)  -- straight @ +213
def VR_BB_start_49 : Nat × Nat := (214, 1)  -- call @ +214
def VR_BB_start_50 : Nat × Nat := (215, 2)  -- branch-terminated @ +215
def VR_BB_start_51 : Nat × Nat := (217, 4)  -- straight @ +217
def VR_BB_start_52 : Nat × Nat := (221, 1)  -- call @ +221
def VR_BB_start_53 : Nat × Nat := (222, 1)  -- j @ +222
def VR_BB_start_54 : Nat × Nat := (223, 3)  -- branch-terminated @ +223
def VR_BB_start_55 : Nat × Nat := (226, 6)  -- straight @ +226
def VR_BB_start_56 : Nat × Nat := (232, 1)  -- j @ +232
def VR_BB_start_57 : Nat × Nat := (233, 6)  -- straight @ +233
def VR_BB_start_58 : Nat × Nat := (239, 17)  -- straight @ +239
def VR_BB_start_59 : Nat × Nat := (256, 1)  -- ecall @ +256
def VR_BB_start_60 : Nat × Nat := (257, 1)  -- straight @ +257
def VR_BB_start_61 : Nat × Nat := (258, 1)  -- call @ +258
def VR_BB_start_62 : Nat × Nat := (259, 4)  -- straight @ +259
def VR_BB_start_63 : Nat × Nat := (263, 1)  -- j @ +263
def VR_BB_start_64 : Nat × Nat := (264, 1)  -- straight @ +264
def VR_BB_start_65 : Nat × Nat := (265, 49)  -- straight @ +265
def VR_BB_start_66 : Nat × Nat := (314, 1)  -- ecall @ +314
def VR_BB_start_67 : Nat × Nat := (315, 1)  -- straight @ +315
def VR_BB_start_68 : Nat × Nat := (316, 1)  -- call @ +316
def VR_BB_start_69 : Nat × Nat := (317, 1)  -- branch-terminated @ +317
def VR_BB_start_70 : Nat × Nat := (318, 6)  -- straight @ +318
def VR_BB_start_71 : Nat × Nat := (324, 1)  -- call @ +324
def VR_BB_start_72 : Nat × Nat := (325, 4)  -- branch-terminated @ +325
def VR_BB_start_73 : Nat × Nat := (329, 5)  -- branch-terminated @ +329
def VR_BB_start_74 : Nat × Nat := (334, 3)  -- branch-terminated @ +334
def VR_BB_start_75 : Nat × Nat := (337, 2)  -- straight @ +337
def VR_BB_start_76 : Nat × Nat := (339, 1)  -- ecall @ +339
def VR_BB_start_77 : Nat × Nat := (340, 10)  -- branch-terminated @ +340
def VR_BB_start_78 : Nat × Nat := (350, 2)  -- straight @ +350
def VR_BB_start_79 : Nat × Nat := (352, 1)  -- ecall @ +352
def VR_BB_init_tables_0 : Nat × Nat := (353, 4)  -- straight @ +0
def VR_BB_init_tables_1 : Nat × Nat := (357, 2)  -- branch-terminated @ +4
def VR_BB_init_tables_2 : Nat × Nat := (359, 8)  -- jump-terminated @ +6
def VR_BB_init_tables_3 : Nat × Nat := (367, 19)  -- straight @ +14
def VR_BB_init_tables_4 : Nat × Nat := (386, 1)  -- ret @ +33
def VR_BB_bgs_build_dp_0 : Nat × Nat := (387, 3)  -- straight @ +0
def VR_BB_bgs_build_dp_1 : Nat × Nat := (390, 4)  -- branch-terminated @ +3
def VR_BB_bgs_build_dp_2 : Nat × Nat := (394, 7)  -- straight @ +7
def VR_BB_bgs_build_dp_3 : Nat × Nat := (401, 4)  -- straight @ +14
def VR_BB_bgs_build_dp_4 : Nat × Nat := (405, 2)  -- straight @ +18
def VR_BB_bgs_build_dp_5 : Nat × Nat := (407, 10)  -- branch-terminated @ +20
def VR_BB_bgs_build_dp_6 : Nat × Nat := (417, 1)  -- branch-terminated @ +30
def VR_BB_bgs_build_dp_7 : Nat × Nat := (418, 7)  -- branch-terminated @ +31
def VR_BB_bgs_build_dp_8 : Nat × Nat := (425, 2)  -- branch-terminated @ +38
def VR_BB_bgs_build_dp_9 : Nat × Nat := (427, 1)  -- ret @ +40
def VR_BB_bgs_unrank_0 : Nat × Nat := (428, 9)  -- straight @ +0
def VR_BB_bgs_unrank_1 : Nat × Nat := (437, 3)  -- straight @ +9
def VR_BB_bgs_unrank_2 : Nat × Nat := (440, 9)  -- branch-terminated @ +12
def VR_BB_bgs_unrank_3 : Nat × Nat := (449, 2)  -- straight @ +21
def VR_BB_bgs_unrank_4 : Nat × Nat := (451, 1)  -- j @ +23
def VR_BB_bgs_unrank_5 : Nat × Nat := (452, 5)  -- branch-terminated @ +24
def VR_BB_bgs_unrank_6 : Nat × Nat := (457, 1)  -- straight @ +29
def VR_BB_bgs_unrank_7 : Nat × Nat := (458, 1)  -- ret @ +30
def VR_BB_bgs_check_hmsg_0 : Nat × Nat := (459, 12)  -- branch-terminated @ +0
def VR_BB_bgs_check_hmsg_1 : Nat × Nat := (471, 4)  -- branch-terminated @ +12
def VR_BB_bgs_check_hmsg_2 : Nat × Nat := (475, 10)  -- branch-terminated @ +16
def VR_BB_bgs_check_hmsg_3 : Nat × Nat := (485, 8)  -- branch-terminated @ +26
def VR_BB_bgs_check_hmsg_4 : Nat × Nat := (493, 1)  -- straight @ +34
def VR_BB_bgs_check_hmsg_5 : Nat × Nat := (494, 1)  -- ret @ +35
def VR_BB_bgs_check_hmsg_6 : Nat × Nat := (495, 1)  -- straight @ +36
def VR_BB_bgs_check_hmsg_7 : Nat × Nat := (496, 1)  -- ret @ +37
def VR_BB_bgs_extract_ranks_0 : Nat × Nat := (497, 18)  -- straight @ +0
def VR_BB_bgs_extract_ranks_1 : Nat × Nat := (515, 7)  -- branch-terminated @ +18
def VR_BB_bgs_extract_ranks_2 : Nat × Nat := (522, 9)  -- straight @ +25
def VR_BB_bgs_extract_ranks_3 : Nat × Nat := (531, 7)  -- branch-terminated @ +34
def VR_BB_bgs_extract_ranks_4 : Nat × Nat := (538, 2)  -- straight @ +41
def VR_BB_bgs_extract_ranks_5 : Nat × Nat := (540, 9)  -- branch-terminated @ +43
def VR_BB_bgs_extract_ranks_6 : Nat × Nat := (549, 1)  -- ret @ +52
def VR_BB_decode_wots_0 : Nat × Nat := (550, 9)  -- branch-terminated @ +0
def VR_BB_decode_wots_1 : Nat × Nat := (559, 5)  -- branch-terminated @ +9
def VR_BB_decode_wots_2 : Nat × Nat := (564, 1)  -- branch-terminated @ +14
def VR_BB_decode_wots_3 : Nat × Nat := (565, 2)  -- branch-terminated @ +15
def VR_BB_decode_wots_4 : Nat × Nat := (567, 5)  -- branch-terminated @ +17
def VR_BB_decode_wots_5 : Nat × Nat := (572, 2)  -- branch-terminated @ +22
def VR_BB_decode_wots_6 : Nat × Nat := (574, 1)  -- straight @ +24
def VR_BB_decode_wots_7 : Nat × Nat := (575, 2)  -- branch-terminated @ +25
def VR_BB_decode_wots_8 : Nat × Nat := (577, 13)  -- straight @ +27
def VR_BB_decode_wots_9 : Nat × Nat := (590, 5)  -- branch-terminated @ +40
def VR_BB_decode_wots_10 : Nat × Nat := (595, 2)  -- straight @ +45
def VR_BB_decode_wots_11 : Nat × Nat := (597, 3)  -- branch-terminated @ +47
def VR_BB_decode_wots_12 : Nat × Nat := (600, 2)  -- straight @ +50
def VR_BB_decode_wots_13 : Nat × Nat := (602, 5)  -- branch-terminated @ +52
def VR_BB_decode_wots_14 : Nat × Nat := (607, 2)  -- straight @ +57
def VR_BB_decode_wots_15 : Nat × Nat := (609, 3)  -- branch-terminated @ +59
def VR_BB_decode_wots_16 : Nat × Nat := (612, 1)  -- branch-terminated @ +62
def VR_BB_decode_wots_17 : Nat × Nat := (613, 2)  -- branch-terminated @ +63
def VR_BB_decode_wots_18 : Nat × Nat := (615, 4)  -- straight @ +65
def VR_BB_decode_wots_19 : Nat × Nat := (619, 1)  -- ret @ +69
def VR_BB_decode_wots_20 : Nat × Nat := (620, 1)  -- straight @ +70
def VR_BB_decode_wots_21 : Nat × Nat := (621, 1)  -- ret @ +71
def VR_BB_run_chain_0 : Nat × Nat := (622, 1)  -- branch-terminated @ +0
def VR_BB_run_chain_1 : Nat × Nat := (623, 12)  -- straight @ +1
def VR_BB_run_chain_2 : Nat × Nat := (635, 10)  -- straight @ +13
def VR_BB_run_chain_3 : Nat × Nat := (645, 1)  -- ecall @ +23
def VR_BB_run_chain_4 : Nat × Nat := (646, 5)  -- branch-terminated @ +24
def VR_BB_run_chain_5 : Nat × Nat := (651, 1)  -- straight @ +29
def VR_BB_run_chain_6 : Nat × Nat := (652, 9)  -- branch-terminated @ +30
def VR_BB_run_chain_7 : Nat × Nat := (661, 1)  -- ret @ +39
def VR_BB_hout_red_0 : Nat × Nat := (662, 14)  -- straight @ +0
def VR_BB_hout_red_1 : Nat × Nat := (676, 1)  -- ret @ +14
def VR_BB_write_sig_node_0 : Nat × Nat := (677, 6)  -- straight @ +0
def VR_BB_write_sig_node_1 : Nat × Nat := (683, 1)  -- ret @ +6
def VR_BB_read_sig_node_0 : Nat × Nat := (684, 6)  -- straight @ +0
def VR_BB_read_sig_node_1 : Nat × Nat := (690, 1)  -- ret @ +6
def VR_BB_ht_ver_tree_0 : Nat × Nat := (691, 7)  -- straight @ +0
def VR_BB_ht_ver_tree_1 : Nat × Nat := (698, 4)  -- branch-terminated @ +7
def VR_BB_ht_ver_tree_2 : Nat × Nat := (702, 3)  -- straight @ +11
def VR_BB_ht_ver_tree_3 : Nat × Nat := (705, 1)  -- call @ +14
def VR_BB_ht_ver_tree_4 : Nat × Nat := (706, 11)  -- straight @ +15
def VR_BB_ht_ver_tree_5 : Nat × Nat := (717, 1)  -- call @ +26
def VR_BB_ht_ver_tree_6 : Nat × Nat := (718, 10)  -- branch-terminated @ +27
def VR_BB_ht_ver_tree_7 : Nat × Nat := (728, 14)  -- straight @ +37
def VR_BB_ht_ver_tree_8 : Nat × Nat := (742, 6)  -- branch-terminated @ +51
def VR_BB_ht_ver_tree_9 : Nat × Nat := (748, 5)  -- branch-terminated @ +57
def VR_BB_ht_ver_tree_10 : Nat × Nat := (753, 3)  -- branch-terminated @ +62
def VR_BB_ht_ver_tree_11 : Nat × Nat := (756, 4)  -- straight @ +65
def VR_BB_ht_ver_tree_12 : Nat × Nat := (760, 1)  -- ecall @ +69
def VR_BB_ht_ver_tree_13 : Nat × Nat := (761, 1)  -- straight @ +70
def VR_BB_ht_ver_tree_14 : Nat × Nat := (762, 1)  -- call @ +71
def VR_BB_ht_ver_tree_15 : Nat × Nat := (763, 2)  -- straight @ +72
def VR_BB_ht_ver_tree_16 : Nat × Nat := (765, 4)  -- straight @ +74
def VR_BB_ht_ver_tree_17 : Nat × Nat := (769, 1)  -- call @ +78
def VR_BB_ht_ver_tree_18 : Nat × Nat := (770, 2)  -- branch-terminated @ +79
def VR_BB_ht_ver_tree_19 : Nat × Nat := (772, 2)  -- branch-terminated @ +81
def VR_BB_ht_ver_tree_20 : Nat × Nat := (774, 1)  -- straight @ +83
def VR_BB_ht_ver_tree_21 : Nat × Nat := (775, 1)  -- call @ +84
def VR_BB_ht_ver_tree_22 : Nat × Nat := (776, 1)  -- j @ +85
def VR_BB_ht_ver_tree_23 : Nat × Nat := (777, 3)  -- branch-terminated @ +86
def VR_BB_ht_ver_tree_24 : Nat × Nat := (780, 6)  -- straight @ +89
def VR_BB_ht_ver_tree_25 : Nat × Nat := (786, 1)  -- j @ +95
def VR_BB_ht_ver_tree_26 : Nat × Nat := (787, 6)  -- straight @ +96
def VR_BB_ht_ver_tree_27 : Nat × Nat := (793, 19)  -- straight @ +102
def VR_BB_ht_ver_tree_28 : Nat × Nat := (812, 1)  -- ecall @ +121
def VR_BB_ht_ver_tree_29 : Nat × Nat := (813, 1)  -- straight @ +122
def VR_BB_ht_ver_tree_30 : Nat × Nat := (814, 1)  -- call @ +123
def VR_BB_ht_ver_tree_31 : Nat × Nat := (815, 2)  -- branch-terminated @ +124
def VR_BB_ht_ver_tree_32 : Nat × Nat := (817, 4)  -- straight @ +126
def VR_BB_ht_ver_tree_33 : Nat × Nat := (821, 1)  -- ret @ +130
def VR_BB_store_child_0 : Nat × Nat := (822, 3)  -- branch-terminated @ +0
def VR_BB_store_child_1 : Nat × Nat := (825, 6)  -- straight @ +3
def VR_BB_store_child_2 : Nat × Nat := (831, 1)  -- ret @ +9
def VR_BB_store_child_3 : Nat × Nat := (832, 6)  -- straight @ +10
def VR_BB_store_child_4 : Nat × Nat := (838, 1)  -- ret @ +16
def VR_BB_get_bits_0 : Nat × Nat := (839, 14)  -- straight @ +0
def VR_BB_get_bits_1 : Nat × Nat := (853, 1)  -- ret @ +14
def VR_BB_divmod_limbs_0 : Nat × Nat := (854, 4)  -- straight @ +0
def VR_BB_divmod_limbs_1 : Nat × Nat := (858, 9)  -- branch-terminated @ +4
def VR_BB_divmod_limbs_2 : Nat × Nat := (867, 1)  -- straight @ +13
def VR_BB_divmod_limbs_3 : Nat × Nat := (868, 1)  -- ret @ +14
def VR_BB_unpack_sig_0 : Nat × Nat := (869, 5)  -- straight @ +0
def VR_BB_unpack_sig_1 : Nat × Nat := (874, 1)  -- call @ +5
def VR_BB_unpack_sig_2 : Nat × Nat := (875, 1)  -- branch-terminated @ +6
def VR_BB_unpack_sig_3 : Nat × Nat := (876, 4)  -- straight @ +7
def VR_BB_unpack_sig_4 : Nat × Nat := (880, 6)  -- branch-terminated @ +11
def VR_BB_unpack_sig_5 : Nat × Nat := (886, 2)  -- straight @ +17
def VR_BB_unpack_sig_6 : Nat × Nat := (888, 1)  -- call @ +19
def VR_BB_unpack_sig_7 : Nat × Nat := (889, 4)  -- straight @ +20
def VR_BB_unpack_sig_8 : Nat × Nat := (893, 1)  -- straight @ +24
def VR_BB_unpack_sig_9 : Nat × Nat := (894, 1)  -- call @ +25
def VR_BB_unpack_sig_10 : Nat × Nat := (895, 8)  -- branch-terminated @ +26
def VR_BB_unpack_sig_11 : Nat × Nat := (903, 3)  -- straight @ +34
def VR_BB_unpack_sig_12 : Nat × Nat := (906, 2)  -- straight @ +37
def VR_BB_unpack_sig_13 : Nat × Nat := (908, 1)  -- call @ +39
def VR_BB_unpack_sig_14 : Nat × Nat := (909, 2)  -- straight @ +40
def VR_BB_unpack_sig_15 : Nat × Nat := (911, 6)  -- branch-terminated @ +42
def VR_BB_unpack_sig_16 : Nat × Nat := (917, 2)  -- branch-terminated @ +48
def VR_BB_unpack_sig_17 : Nat × Nat := (919, 1)  -- straight @ +50
def VR_BB_unpack_sig_18 : Nat × Nat := (920, 1)  -- call @ +51
def VR_BB_unpack_sig_19 : Nat × Nat := (921, 3)  -- straight @ +52
def VR_BB_unpack_sig_20 : Nat × Nat := (924, 2)  -- straight @ +55
def VR_BB_unpack_sig_21 : Nat × Nat := (926, 1)  -- call @ +57
def VR_BB_unpack_sig_22 : Nat × Nat := (927, 2)  -- straight @ +58
def VR_BB_unpack_sig_23 : Nat × Nat := (929, 6)  -- branch-terminated @ +60
def VR_BB_unpack_sig_24 : Nat × Nat := (935, 2)  -- branch-terminated @ +66
def VR_BB_unpack_sig_25 : Nat × Nat := (937, 1)  -- straight @ +68
def VR_BB_unpack_sig_26 : Nat × Nat := (938, 1)  -- call @ +69
def VR_BB_unpack_sig_27 : Nat × Nat := (939, 6)  -- straight @ +70
def VR_BB_unpack_sig_28 : Nat × Nat := (945, 5)  -- branch-terminated @ +76
def VR_BB_unpack_sig_29 : Nat × Nat := (950, 1)  -- branch-terminated @ +81
def VR_BB_unpack_sig_30 : Nat × Nat := (951, 5)  -- straight @ +82
def VR_BB_unpack_sig_31 : Nat × Nat := (956, 2)  -- straight @ +87
def VR_BB_unpack_sig_32 : Nat × Nat := (958, 1)  -- call @ +89
def VR_BB_unpack_sig_33 : Nat × Nat := (959, 3)  -- branch-terminated @ +90
def VR_BB_unpack_sig_34 : Nat × Nat := (962, 6)  -- straight @ +93
def VR_BB_unpack_sig_35 : Nat × Nat := (968, 1)  -- call @ +99
def VR_BB_unpack_sig_36 : Nat × Nat := (969, 9)  -- straight @ +100
def VR_BB_unpack_sig_37 : Nat × Nat := (978, 1)  -- j @ +109
def VR_BB_unpack_sig_38 : Nat × Nat := (979, 2)  -- straight @ +110
def VR_BB_unpack_sig_39 : Nat × Nat := (981, 1)  -- call @ +112
def VR_BB_unpack_sig_40 : Nat × Nat := (982, 3)  -- straight @ +113
def VR_BB_unpack_sig_41 : Nat × Nat := (985, 1)  -- straight @ +116
def VR_BB_unpack_sig_42 : Nat × Nat := (986, 1)  -- call @ +117
def VR_BB_unpack_sig_43 : Nat × Nat := (987, 2)  -- branch-terminated @ +118
def VR_BB_unpack_sig_44 : Nat × Nat := (989, 1)  -- straight @ +120
def VR_BB_unpack_sig_45 : Nat × Nat := (990, 1)  -- j @ +121
def VR_BB_unpack_sig_46 : Nat × Nat := (991, 1)  -- straight @ +122
def VR_BB_unpack_sig_47 : Nat × Nat := (992, 2)  -- straight @ +123
def VR_BB_unpack_sig_48 : Nat × Nat := (994, 1)  -- ret @ +125

def VR_CALL_start_init_tables : Nat := 0
def VR_CALLPC_start_init_tables : BitVec 64 := 0x1000#64
def VR_CALL_start_bgs_build_dp : Nat := 1
def VR_CALLPC_start_bgs_build_dp : BitVec 64 := 0x1004#64
def VR_CALL_start_unpack_sig : Nat := 2
def VR_CALLPC_start_unpack_sig : BitVec 64 := 0x1008#64
def VR_CALL_start_read_sig_node_1 : Nat := 5
def VR_CALLPC_start_read_sig_node_1 : BitVec 64 := 0x1014#64
def VR_CALL_start_bgs_check_hmsg : Nat := 27
def VR_CALLPC_start_bgs_check_hmsg : BitVec 64 := 0x106c#64
def VR_CALL_start_bgs_extract_ranks : Nat := 29
def VR_CALLPC_start_bgs_extract_ranks : BitVec 64 := 0x1074#64
def VR_CALL_start_bgs_unrank : Nat := 42
def VR_CALLPC_start_bgs_unrank : BitVec 64 := 0x10a8#64
def VR_CALL_start_read_sig_node_2 : Nat := 72
def VR_CALLPC_start_read_sig_node_2 : BitVec 64 := 0x1120#64
def VR_CALL_start_run_chain_1 : Nat := 90
def VR_CALLPC_start_run_chain_1 : BitVec 64 := 0x1168#64
def VR_CALL_start_hout_red_1 : Nat := 118
def VR_CALLPC_start_hout_red_1 : BitVec 64 := 0x11d8#64
def VR_CALL_start_run_chain_2 : Nat := 137
def VR_CALLPC_start_run_chain_2 : BitVec 64 := 0x1224#64
def VR_CALL_start_read_sig_node_3 : Nat := 142
def VR_CALLPC_start_read_sig_node_3 : BitVec 64 := 0x1238#64
def VR_CALL_start_run_chain_3 : Nat := 162
def VR_CALLPC_start_run_chain_3 : BitVec 64 := 0x1288#64
def VR_CALL_start_hout_red_2 : Nat := 201
def VR_CALLPC_start_hout_red_2 : BitVec 64 := 0x1324#64
def VR_CALL_start_read_sig_node_4 : Nat := 214
def VR_CALLPC_start_read_sig_node_4 : BitVec 64 := 0x1358#64
def VR_CALL_start_store_child : Nat := 221
def VR_CALLPC_start_store_child : BitVec 64 := 0x1374#64
def VR_CALL_start_hout_red_3 : Nat := 258
def VR_CALLPC_start_hout_red_3 : BitVec 64 := 0x1408#64
def VR_CALL_start_decode_wots : Nat := 316
def VR_CALLPC_start_decode_wots : BitVec 64 := 0x14f0#64
def VR_CALL_start_ht_ver_tree : Nat := 324
def VR_CALLPC_start_ht_ver_tree : BitVec 64 := 0x1510#64
def VR_CALL_ht_ver_tree_read_sig_node_1 : Nat := 705
def VR_CALLPC_ht_ver_tree_read_sig_node_1 : BitVec 64 := 0x1b04#64
def VR_CALL_ht_ver_tree_run_chain : Nat := 717
def VR_CALLPC_ht_ver_tree_run_chain : BitVec 64 := 0x1b34#64
def VR_CALL_ht_ver_tree_hout_red_1 : Nat := 762
def VR_CALLPC_ht_ver_tree_hout_red_1 : BitVec 64 := 0x1be8#64
def VR_CALL_ht_ver_tree_read_sig_node_2 : Nat := 769
def VR_CALLPC_ht_ver_tree_read_sig_node_2 : BitVec 64 := 0x1c04#64
def VR_CALL_ht_ver_tree_store_child : Nat := 775
def VR_CALLPC_ht_ver_tree_store_child : BitVec 64 := 0x1c1c#64
def VR_CALL_ht_ver_tree_hout_red_2 : Nat := 814
def VR_CALLPC_ht_ver_tree_hout_red_2 : BitVec 64 := 0x1cb8#64
def VR_CALL_unpack_sig_get_bits_1 : Nat := 874
def VR_CALLPC_unpack_sig_get_bits_1 : BitVec 64 := 0x1da8#64
def VR_CALL_unpack_sig_get_bits_2 : Nat := 888
def VR_CALLPC_unpack_sig_get_bits_2 : BitVec 64 := 0x1de0#64
def VR_CALL_unpack_sig_divmod_limbs_1 : Nat := 894
def VR_CALLPC_unpack_sig_divmod_limbs_1 : BitVec 64 := 0x1df8#64
def VR_CALL_unpack_sig_divmod_limbs_2 : Nat := 908
def VR_CALLPC_unpack_sig_divmod_limbs_2 : BitVec 64 := 0x1e30#64
def VR_CALL_unpack_sig_divmod_limbs_3 : Nat := 920
def VR_CALLPC_unpack_sig_divmod_limbs_3 : BitVec 64 := 0x1e60#64
def VR_CALL_unpack_sig_divmod_limbs_4 : Nat := 926
def VR_CALLPC_unpack_sig_divmod_limbs_4 : BitVec 64 := 0x1e78#64
def VR_CALL_unpack_sig_divmod_limbs_5 : Nat := 938
def VR_CALLPC_unpack_sig_divmod_limbs_5 : BitVec 64 := 0x1ea8#64
def VR_CALL_unpack_sig_get_bits_3 : Nat := 958
def VR_CALLPC_unpack_sig_get_bits_3 : BitVec 64 := 0x1ef8#64
def VR_CALL_unpack_sig_get_bits_4 : Nat := 968
def VR_CALLPC_unpack_sig_get_bits_4 : BitVec 64 := 0x1f20#64
def VR_CALL_unpack_sig_get_bits_5 : Nat := 981
def VR_CALLPC_unpack_sig_get_bits_5 : BitVec 64 := 0x1f54#64
def VR_CALL_unpack_sig_write_sig_node : Nat := 986
def VR_CALLPC_unpack_sig_write_sig_node : BitVec 64 := 0x1f68#64

theorem VR_PC_start_eq_images : VR_PC_start = Images.VR_PC_start := rfl
theorem VR_PC_ver_bgs_layer_eq_images : VR_PC_ver_bgs_layer = Images.VR_PC_ver_bgs_layer := rfl
theorem VR_PC_bo_l1_eq_images : VR_PC_bo_l1 = Images.VR_PC_bo_l1 := rfl
theorem VR_PC_bo_top_eq_images : VR_PC_bo_top = Images.VR_PC_bo_top := rfl
theorem VR_PC_bo_leaf_eq_images : VR_PC_bo_leaf = Images.VR_PC_bo_leaf := rfl
theorem VR_PC_ver_bgs_climb_init_eq_images : VR_PC_ver_bgs_climb_init = Images.VR_PC_ver_bgs_climb_init := rfl
theorem VR_PC_ver_bgs_climb_eq_images : VR_PC_ver_bgs_climb = Images.VR_PC_ver_bgs_climb := rfl
theorem VR_PC_vbc_odd_eq_images : VR_PC_vbc_odd = Images.VR_PC_vbc_odd := rfl
theorem VR_PC_vbc_node_ecall_eq_images : VR_PC_vbc_node_ecall = Images.VR_PC_vbc_node_ecall := rfl
theorem VR_PC_ver_u_loop_eq_images : VR_PC_ver_u_loop = Images.VR_PC_ver_u_loop := rfl
theorem VR_PC_vu_do_h_eq_images : VR_PC_vu_do_h = Images.VR_PC_vu_do_h := rfl
theorem VR_PC_vu_odd_eq_images : VR_PC_vu_odd = Images.VR_PC_vu_odd := rfl
theorem VR_PC_vu_ecall_eq_images : VR_PC_vu_ecall = Images.VR_PC_vu_ecall := rfl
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
theorem VR_PC_ber_l0_eq_images : VR_PC_ber_l0 = Images.VR_PC_ber_l0 := rfl
theorem VR_PC_ber_l1_eq_images : VR_PC_ber_l1 = Images.VR_PC_ber_l1 := rfl
theorem VR_PC_ber_m_eq_images : VR_PC_ber_m = Images.VR_PC_ber_m := rfl
theorem VR_PC_decode_wots_eq_images : VR_PC_decode_wots = Images.VR_PC_decode_wots := rfl
theorem VR_PC_dw_lim_ok_eq_images : VR_PC_dw_lim_ok = Images.VR_PC_dw_lim_ok := rfl
theorem VR_PC_dw_red_eq_images : VR_PC_dw_red = Images.VR_PC_dw_red := rfl
theorem VR_PC_dw_red_ns_eq_images : VR_PC_dw_red_ns = Images.VR_PC_dw_red_ns := rfl
theorem VR_PC_dw_red_done_eq_images : VR_PC_dw_red_done = Images.VR_PC_dw_red_done := rfl
theorem VR_PC_dw_loop0_eq_images : VR_PC_dw_loop0 = Images.VR_PC_dw_loop0 := rfl
theorem VR_PC_dw_n0_eq_images : VR_PC_dw_n0 = Images.VR_PC_dw_n0 := rfl
theorem VR_PC_dw_loop1_eq_images : VR_PC_dw_loop1 = Images.VR_PC_dw_loop1 := rfl
theorem VR_PC_dw_n1_eq_images : VR_PC_dw_n1 = Images.VR_PC_dw_n1 := rfl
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
theorem VR_PC_hvt_odd_eq_images : VR_PC_hvt_odd = Images.VR_PC_hvt_odd := rfl
theorem VR_PC_hvt_h_ecall_eq_images : VR_PC_hvt_h_ecall = Images.VR_PC_hvt_h_ecall := rfl
theorem VR_PC_hvt_done_eq_images : VR_PC_hvt_done = Images.VR_PC_hvt_done := rfl
theorem VR_PC_store_child_eq_images : VR_PC_store_child = Images.VR_PC_store_child := rfl
theorem VR_PC_sc_odd_eq_images : VR_PC_sc_odd = Images.VR_PC_sc_odd := rfl
theorem VR_PC_get_bits_eq_images : VR_PC_get_bits = Images.VR_PC_get_bits := rfl
theorem VR_PC_divmod_limbs_eq_images : VR_PC_divmod_limbs = Images.VR_PC_divmod_limbs := rfl
theorem VR_PC_dml_loop_eq_images : VR_PC_dml_loop = Images.VR_PC_dml_loop := rfl
theorem VR_PC_unpack_sig_eq_images : VR_PC_unpack_sig = Images.VR_PC_unpack_sig := rfl
theorem VR_PC_us_cp_l_eq_images : VR_PC_us_cp_l = Images.VR_PC_us_cp_l := rfl
theorem VR_PC_us_ctr_eq_images : VR_PC_us_ctr = Images.VR_PC_us_ctr := rfl
theorem VR_PC_us_s1_c4_eq_images : VR_PC_us_s1_c4 = Images.VR_PC_us_s1_c4 := rfl
theorem VR_PC_us_s1_d4_eq_images : VR_PC_us_s1_d4 = Images.VR_PC_us_s1_d4 := rfl
theorem VR_PC_us_wh_c5_eq_images : VR_PC_us_wh_c5 = Images.VR_PC_us_wh_c5 := rfl
theorem VR_PC_us_wh_d5_eq_images : VR_PC_us_wh_d5 = Images.VR_PC_us_wh_d5 := rfl
theorem VR_PC_us_zchk_eq_images : VR_PC_us_zchk = Images.VR_PC_us_zchk := rfl
theorem VR_PC_us_raw_eq_images : VR_PC_us_raw = Images.VR_PC_us_raw := rfl
theorem VR_PC_us_raw_r_eq_images : VR_PC_us_raw_r = Images.VR_PC_us_raw_r := rfl
theorem VR_PC_us_raw_write_eq_images : VR_PC_us_raw_write = Images.VR_PC_us_raw_write := rfl
theorem VR_PC_us_fail_eq_images : VR_PC_us_fail = Images.VR_PC_us_fail := rfl
theorem VR_PC_us_ret_eq_images : VR_PC_us_ret = Images.VR_PC_us_ret := rfl

end ShrincsGolfCandidate.Bgs4.Machine.AutoLayout
