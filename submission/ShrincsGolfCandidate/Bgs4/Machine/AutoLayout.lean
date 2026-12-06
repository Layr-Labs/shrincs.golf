import ShrincsGolfCandidate.Bgs4.Machine.Images
import ShrincsGolfCandidate.Bgs4.Machine.Rv

/-! # RV64IM instruction layout

Instruction offsets and code slices for the V5 program images.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.AutoLayout

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.Bgs4.Machine.Images ShrincsGolfCandidate.Bgs4.Machine.Rv


/-! ## `keygen`: 360 words (1440 B) -/

def KG_WORDS : Nat := 360
set_option maxRecDepth 100000 in
theorem KG_WORDS_eq : keygenCode.length = KG_WORDS := by decide

def KG_PC_run_chain : BitVec 64 := 0x1048#64
def KG_PC_rc_loop : BitVec 64 := 0x107c#64
def KG_PC_rc_red : BitVec 64 := 0x10c0#64
def KG_PC_rc_done : BitVec 64 := 0x10e4#64
def KG_PC_hout_red : BitVec 64 := 0x10e8#64
def KG_PC_write_sig_node : BitVec 64 := 0x1124#64
def KG_PC_ht_build_tree : BitVec 64 := 0x1140#64
def KG_PC_hbt_leaf_loop : BitVec 64 := 0x1168#64
def KG_PC_hbt_chain_loop : BitVec 64 := 0x1188#64
def KG_PC_hbt_odd : BitVec 64 := 0x1220#64
def KG_PC_hbt_seed_ok : BitVec 64 := 0x1230#64
def KG_PC_hbt_ci_done : BitVec 64 := 0x128c#64
def KG_PC_hbt_full_chain : BitVec 64 := 0x12bc#64
def KG_PC_hbt_chain_done : BitVec 64 := 0x12c8#64
def KG_PC_hbt_wl : BitVec 64 := 0x12fc#64
def KG_PC_hbt_cp : BitVec 64 := 0x1334#64
def KG_PC_hbt_zp : BitVec 64 := 0x1360#64
def KG_PC_hbt_zp_done : BitVec 64 := 0x136c#64
def KG_PC_hbt_zero_leaf : BitVec 64 := 0x138c#64
def KG_PC_hbt_leaf_ready : BitVec 64 := 0x1398#64
def KG_PC_hbt_climb : BitVec 64 := 0x13a0#64
def KG_PC_hbt_no_auth : BitVec 64 := 0x13bc#64
def KG_PC_hbt_merge : BitVec 64 := 0x13e8#64
def KG_PC_hbt_mhash : BitVec 64 := 0x143c#64
def KG_PC_hbt_mh_go : BitVec 64 := 0x1464#64
def KG_PC_hbt_next_leaf : BitVec 64 := 0x14dc#64
def KG_PC_hbt_tree_done : BitVec 64 := 0x14e4#64
def KG_PC_hbt_pad_leaf : BitVec 64 := 0x1500#64
def KG_PC_hpl_zero : BitVec 64 := 0x158c#64

def KG_IDX_start : Nat := 0
def KG_LEN_start : Nat := 18
def KG_PC_start : BitVec 64 := 0x1000#64
def KG_CODE_start : List (BitVec 32) := (keygenCode.drop 0).take 18
set_option maxRecDepth 100000 in
theorem codeAt_KG_start : CodeAt keygenImage KG_PC_start KG_CODE_start :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage.code.drop ((KG_PC_start.toNat - 0x1000) / 4)).take KG_CODE_start.length = KG_CODE_start
      from rfl) ▸ List.take_prefix _ _⟩

def KG_IDX_run_chain : Nat := 18
def KG_LEN_run_chain : Nat := 40
def KG_CODE_run_chain : List (BitVec 32) := (keygenCode.drop 18).take 40
set_option maxRecDepth 100000 in
theorem codeAt_KG_run_chain : CodeAt keygenImage KG_PC_run_chain KG_CODE_run_chain :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage.code.drop ((KG_PC_run_chain.toNat - 0x1000) / 4)).take KG_CODE_run_chain.length = KG_CODE_run_chain
      from rfl) ▸ List.take_prefix _ _⟩

def KG_IDX_hout_red : Nat := 58
def KG_LEN_hout_red : Nat := 15
def KG_CODE_hout_red : List (BitVec 32) := (keygenCode.drop 58).take 15
set_option maxRecDepth 100000 in
theorem codeAt_KG_hout_red : CodeAt keygenImage KG_PC_hout_red KG_CODE_hout_red :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage.code.drop ((KG_PC_hout_red.toNat - 0x1000) / 4)).take KG_CODE_hout_red.length = KG_CODE_hout_red
      from rfl) ▸ List.take_prefix _ _⟩

def KG_IDX_write_sig_node : Nat := 73
def KG_LEN_write_sig_node : Nat := 7
def KG_CODE_write_sig_node : List (BitVec 32) := (keygenCode.drop 73).take 7
set_option maxRecDepth 100000 in
theorem codeAt_KG_write_sig_node : CodeAt keygenImage KG_PC_write_sig_node KG_CODE_write_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage.code.drop ((KG_PC_write_sig_node.toNat - 0x1000) / 4)).take KG_CODE_write_sig_node.length = KG_CODE_write_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def KG_IDX_ht_build_tree : Nat := 80
def KG_LEN_ht_build_tree : Nat := 240
def KG_CODE_ht_build_tree : List (BitVec 32) := (keygenCode.drop 80).take 240
set_option maxRecDepth 100000 in
theorem codeAt_KG_ht_build_tree : CodeAt keygenImage KG_PC_ht_build_tree KG_CODE_ht_build_tree :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage.code.drop ((KG_PC_ht_build_tree.toNat - 0x1000) / 4)).take KG_CODE_ht_build_tree.length = KG_CODE_ht_build_tree
      from rfl) ▸ List.take_prefix _ _⟩

def KG_IDX_hbt_pad_leaf : Nat := 320
def KG_LEN_hbt_pad_leaf : Nat := 40
def KG_CODE_hbt_pad_leaf : List (BitVec 32) := (keygenCode.drop 320).take 40
set_option maxRecDepth 100000 in
theorem codeAt_KG_hbt_pad_leaf : CodeAt keygenImage KG_PC_hbt_pad_leaf KG_CODE_hbt_pad_leaf :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage.code.drop ((KG_PC_hbt_pad_leaf.toNat - 0x1000) / 4)).take KG_CODE_hbt_pad_leaf.length = KG_CODE_hbt_pad_leaf
      from rfl) ▸ List.take_prefix _ _⟩

/-- Basic blocks of `keygen` (absolute start word, length). -/
def KG_BB_start_0 : Nat × Nat := (0, 9)  -- straight @ +0
def KG_BB_start_1 : Nat × Nat := (9, 1)  -- call @ +11
def KG_BB_start_2 : Nat × Nat := (10, 7)  -- straight @ +12
def KG_BB_start_3 : Nat × Nat := (17, 1)  -- ecall @ +19
def KG_BB_run_chain_0 : Nat × Nat := (18, 1)  -- branch-terminated @ +0
def KG_BB_run_chain_1 : Nat × Nat := (19, 12)  -- straight @ +1
def KG_BB_run_chain_2 : Nat × Nat := (31, 10)  -- straight @ +13
def KG_BB_run_chain_3 : Nat × Nat := (41, 1)  -- ecall @ +23
def KG_BB_run_chain_4 : Nat × Nat := (42, 5)  -- branch-terminated @ +24
def KG_BB_run_chain_5 : Nat × Nat := (47, 1)  -- straight @ +29
def KG_BB_run_chain_6 : Nat × Nat := (48, 9)  -- branch-terminated @ +30
def KG_BB_run_chain_7 : Nat × Nat := (57, 1)  -- ret @ +39
def KG_BB_hout_red_0 : Nat × Nat := (58, 14)  -- straight @ +0
def KG_BB_hout_red_1 : Nat × Nat := (72, 1)  -- ret @ +14
def KG_BB_write_sig_node_0 : Nat × Nat := (73, 6)  -- straight @ +0
def KG_BB_write_sig_node_1 : Nat × Nat := (79, 1)  -- ret @ +6
def KG_BB_ht_build_tree_0 : Nat × Nat := (80, 10)  -- straight @ +0
def KG_BB_ht_build_tree_1 : Nat × Nat := (90, 6)  -- branch-terminated @ +10
def KG_BB_ht_build_tree_2 : Nat × Nat := (96, 2)  -- straight @ +16
def KG_BB_ht_build_tree_3 : Nat × Nat := (98, 2)  -- branch-terminated @ +18
def KG_BB_ht_build_tree_4 : Nat × Nat := (100, 24)  -- straight @ +20
def KG_BB_ht_build_tree_5 : Nat × Nat := (124, 1)  -- ecall @ +44
def KG_BB_ht_build_tree_6 : Nat × Nat := (125, 10)  -- straight @ +45
def KG_BB_ht_build_tree_7 : Nat × Nat := (135, 1)  -- j @ +55
def KG_BB_ht_build_tree_8 : Nat × Nat := (136, 4)  -- straight @ +56
def KG_BB_ht_build_tree_9 : Nat × Nat := (140, 8)  -- branch-terminated @ +60
def KG_BB_ht_build_tree_10 : Nat × Nat := (148, 7)  -- straight @ +68
def KG_BB_ht_build_tree_11 : Nat × Nat := (155, 1)  -- call @ +75
def KG_BB_ht_build_tree_12 : Nat × Nat := (156, 4)  -- branch-terminated @ +76
def KG_BB_ht_build_tree_13 : Nat × Nat := (160, 3)  -- straight @ +80
def KG_BB_ht_build_tree_14 : Nat × Nat := (163, 1)  -- call @ +83
def KG_BB_ht_build_tree_15 : Nat × Nat := (164, 2)  -- branch-terminated @ +84
def KG_BB_ht_build_tree_16 : Nat × Nat := (166, 7)  -- straight @ +86
def KG_BB_ht_build_tree_17 : Nat × Nat := (173, 1)  -- call @ +93
def KG_BB_ht_build_tree_18 : Nat × Nat := (174, 1)  -- j @ +94
def KG_BB_ht_build_tree_19 : Nat × Nat := (175, 2)  -- straight @ +95
def KG_BB_ht_build_tree_20 : Nat × Nat := (177, 1)  -- call @ +97
def KG_BB_ht_build_tree_21 : Nat × Nat := (178, 10)  -- branch-terminated @ +98
def KG_BB_ht_build_tree_22 : Nat × Nat := (188, 1)  -- branch-terminated @ +108
def KG_BB_ht_build_tree_23 : Nat × Nat := (189, 2)  -- branch-terminated @ +109
def KG_BB_ht_build_tree_24 : Nat × Nat := (191, 14)  -- straight @ +111
def KG_BB_ht_build_tree_25 : Nat × Nat := (205, 6)  -- branch-terminated @ +125
def KG_BB_ht_build_tree_26 : Nat × Nat := (211, 5)  -- branch-terminated @ +131
def KG_BB_ht_build_tree_27 : Nat × Nat := (216, 3)  -- branch-terminated @ +136
def KG_BB_ht_build_tree_28 : Nat × Nat := (219, 4)  -- straight @ +139
def KG_BB_ht_build_tree_29 : Nat × Nat := (223, 1)  -- ecall @ +143
def KG_BB_ht_build_tree_30 : Nat × Nat := (224, 1)  -- straight @ +144
def KG_BB_ht_build_tree_31 : Nat × Nat := (225, 1)  -- call @ +145
def KG_BB_ht_build_tree_32 : Nat × Nat := (226, 1)  -- j @ +146
def KG_BB_ht_build_tree_33 : Nat × Nat := (227, 3)  -- straight @ +147
def KG_BB_ht_build_tree_34 : Nat × Nat := (230, 2)  -- straight @ +150
def KG_BB_ht_build_tree_35 : Nat × Nat := (232, 1)  -- branch-terminated @ +152
def KG_BB_ht_build_tree_36 : Nat × Nat := (233, 1)  -- branch-terminated @ +153
def KG_BB_ht_build_tree_37 : Nat × Nat := (234, 3)  -- branch-terminated @ +154
def KG_BB_ht_build_tree_38 : Nat × Nat := (237, 1)  -- straight @ +157
def KG_BB_ht_build_tree_39 : Nat × Nat := (238, 1)  -- call @ +158
def KG_BB_ht_build_tree_40 : Nat × Nat := (239, 1)  -- branch-terminated @ +159
def KG_BB_ht_build_tree_41 : Nat × Nat := (240, 2)  -- branch-terminated @ +160
def KG_BB_ht_build_tree_42 : Nat × Nat := (242, 7)  -- straight @ +162
def KG_BB_ht_build_tree_43 : Nat × Nat := (249, 1)  -- j @ +169
def KG_BB_ht_build_tree_44 : Nat × Nat := (250, 10)  -- branch-terminated @ +170
def KG_BB_ht_build_tree_45 : Nat × Nat := (260, 2)  -- branch-terminated @ +180
def KG_BB_ht_build_tree_46 : Nat × Nat := (262, 8)  -- straight @ +182
def KG_BB_ht_build_tree_47 : Nat × Nat := (270, 1)  -- j @ +190
def KG_BB_ht_build_tree_48 : Nat × Nat := (271, 2)  -- branch-terminated @ +191
def KG_BB_ht_build_tree_49 : Nat × Nat := (273, 3)  -- branch-terminated @ +193
def KG_BB_ht_build_tree_50 : Nat × Nat := (276, 4)  -- straight @ +196
def KG_BB_ht_build_tree_51 : Nat × Nat := (280, 1)  -- j @ +200
def KG_BB_ht_build_tree_52 : Nat × Nat := (281, 25)  -- straight @ +201
def KG_BB_ht_build_tree_53 : Nat × Nat := (306, 1)  -- ecall @ +226
def KG_BB_ht_build_tree_54 : Nat × Nat := (307, 1)  -- straight @ +227
def KG_BB_ht_build_tree_55 : Nat × Nat := (308, 1)  -- call @ +228
def KG_BB_ht_build_tree_56 : Nat × Nat := (309, 1)  -- straight @ +229
def KG_BB_ht_build_tree_57 : Nat × Nat := (310, 1)  -- j @ +230
def KG_BB_ht_build_tree_58 : Nat × Nat := (311, 2)  -- branch-terminated @ +231
def KG_BB_ht_build_tree_59 : Nat × Nat := (313, 6)  -- straight @ +233
def KG_BB_ht_build_tree_60 : Nat × Nat := (319, 1)  -- ret @ +239
def KG_BB_hbt_pad_leaf_0 : Nat × Nat := (320, 20)  -- straight @ +0
def KG_BB_hbt_pad_leaf_1 : Nat × Nat := (340, 1)  -- ecall @ +21
def KG_BB_hbt_pad_leaf_2 : Nat × Nat := (341, 14)  -- straight @ +22
def KG_BB_hbt_pad_leaf_3 : Nat × Nat := (355, 3)  -- branch-terminated @ +36
def KG_BB_hbt_pad_leaf_4 : Nat × Nat := (358, 1)  -- straight @ +39
def KG_BB_hbt_pad_leaf_5 : Nat × Nat := (359, 1)  -- j @ +40

def KG_CALL_start_ht_build_tree : Nat := 9
def KG_CALLPC_start_ht_build_tree : BitVec 64 := 0x1024#64
def KG_CALL_ht_build_tree_run_chain_1 : Nat := 155
def KG_CALLPC_ht_build_tree_run_chain_1 : BitVec 64 := 0x126c#64
def KG_CALL_ht_build_tree_write_sig_node_1 : Nat := 163
def KG_CALLPC_ht_build_tree_write_sig_node_1 : BitVec 64 := 0x128c#64
def KG_CALL_ht_build_tree_run_chain_2 : Nat := 173
def KG_CALLPC_ht_build_tree_run_chain_2 : BitVec 64 := 0x12b4#64
def KG_CALL_ht_build_tree_run_chain_3 : Nat := 177
def KG_CALLPC_ht_build_tree_run_chain_3 : BitVec 64 := 0x12c4#64
def KG_CALL_ht_build_tree_hout_red_1 : Nat := 225
def KG_CALLPC_ht_build_tree_hout_red_1 : BitVec 64 := 0x1384#64
def KG_CALL_ht_build_tree_write_sig_node_2 : Nat := 238
def KG_CALLPC_ht_build_tree_write_sig_node_2 : BitVec 64 := 0x13b8#64
def KG_CALL_ht_build_tree_hout_red_2 : Nat := 308
def KG_CALLPC_ht_build_tree_hout_red_2 : BitVec 64 := 0x14d0#64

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

/-! ## `sign` -/

def SG_WORDS : Nat := 1656

set_option maxRecDepth 10000 in
theorem SG_WORDS_eq : signCode.length = SG_WORDS := rfl

/-- Gate-carry stubs (sign words `1523..1655`, appended after `gamma_select`). -/
def SG_PC_gc_gx : BitVec 64 := 0x27cc#64
def SG_PC_gc_gtree : BitVec 64 := 0x2814#64
def SG_PC_gc_gl3 : BitVec 64 := 0x2884#64
def SG_PC_gc_ttab : BitVec 64 := 0x28ac#64
def SG_PC_gc_gleaft : BitVec 64 := 0x29bc#64

def SG_PC_sign_hmsg_setup : BitVec 64 := Images.SG_PC_sign_hmsg_setup
def SG_PC_sign_hmsg_loop : BitVec 64 := Images.SG_PC_sign_hmsg_loop
def SG_PC_sign_hmsg_next : BitVec 64 := Images.SG_PC_sign_hmsg_next
def SG_PC_sign_fail : BitVec 64 := Images.SG_PC_sign_fail
def SG_PC_sign_reject : BitVec 64 := Images.SG_PC_sign_reject
def SG_PC_sign_hmsg_ok : BitVec 64 := Images.SG_PC_sign_hmsg_ok
def SG_PC_sign_bgs_layer : BitVec 64 := Images.SG_PC_sign_bgs_layer
def SG_PC_sbl_top : BitVec 64 := Images.SG_PC_sbl_top
def SG_PC_sbl_lf : BitVec 64 := Images.SG_PC_sbl_lf
def SG_PC_sign_bgs_tau : BitVec 64 := Images.SG_PC_sign_bgs_tau
def SG_PC_sbt_go : BitVec 64 := Images.SG_PC_sbt_go
def SG_PC_sbl_set_cur : BitVec 64 := Images.SG_PC_sbl_set_cur
def SG_PC_sbl_next : BitVec 64 := Images.SG_PC_sbl_next
def SG_PC_sign_u_level : BitVec 64 := Images.SG_PC_sign_u_level
def SG_PC_sign_u_pair : BitVec 64 := Images.SG_PC_sign_u_pair
def SG_PC_sign_u_merged : BitVec 64 := Images.SG_PC_sign_u_merged
def SG_PC_sign_ht_loop : BitVec 64 := Images.SG_PC_sign_ht_loop
def SG_PC_sign_hwots_loop : BitVec 64 := Images.SG_PC_sign_hwots_loop
def SG_PC_sign_hwots_ok : BitVec 64 := Images.SG_PC_sign_hwots_ok
def SG_PC_init_tables : BitVec 64 := Images.SG_PC_init_tables
def SG_PC_bgs_build_dp : BitVec 64 := Images.SG_PC_bgs_build_dp
def SG_PC_bdp_z : BitVec 64 := Images.SG_PC_bdp_z
def SG_PC_bdp_m : BitVec 64 := Images.SG_PC_bdp_m
def SG_PC_bdp_s : BitVec 64 := Images.SG_PC_bdp_s
def SG_PC_bdp_d : BitVec 64 := Images.SG_PC_bdp_d
def SG_PC_bdp_d_end : BitVec 64 := Images.SG_PC_bdp_d_end
def SG_PC_bgs_unrank : BitVec 64 := Images.SG_PC_bgs_unrank
def SG_PC_bu_j : BitVec 64 := Images.SG_PC_bu_j
def SG_PC_bu_d : BitVec 64 := Images.SG_PC_bu_d
def SG_PC_bu_found : BitVec 64 := Images.SG_PC_bu_found
def SG_PC_bgs_check_hmsg : BitVec 64 := Images.SG_PC_bgs_check_hmsg
def SG_PC_bch_fail : BitVec 64 := Images.SG_PC_bch_fail
def SG_PC_bgs_extract_ranks : BitVec 64 := Images.SG_PC_bgs_extract_ranks
def SG_PC_ber_l0 : BitVec 64 := Images.SG_PC_ber_l0
def SG_PC_ber_l1 : BitVec 64 := Images.SG_PC_ber_l1
def SG_PC_ber_m : BitVec 64 := Images.SG_PC_ber_m
def SG_PC_decode_wots : BitVec 64 := Images.SG_PC_decode_wots
def SG_PC_dw_lim_ok : BitVec 64 := Images.SG_PC_dw_lim_ok
def SG_PC_dw_red : BitVec 64 := Images.SG_PC_dw_red
def SG_PC_dw_red_ns : BitVec 64 := Images.SG_PC_dw_red_ns
def SG_PC_dw_red_done : BitVec 64 := Images.SG_PC_dw_red_done
def SG_PC_dw_loop0 : BitVec 64 := Images.SG_PC_dw_loop0
def SG_PC_dw_n0 : BitVec 64 := Images.SG_PC_dw_n0
def SG_PC_dw_loop1 : BitVec 64 := Images.SG_PC_dw_loop1
def SG_PC_dw_n1 : BitVec 64 := Images.SG_PC_dw_n1
def SG_PC_dw_fail : BitVec 64 := Images.SG_PC_dw_fail
def SG_PC_run_chain : BitVec 64 := Images.SG_PC_run_chain
def SG_PC_rc_loop : BitVec 64 := Images.SG_PC_rc_loop
def SG_PC_rc_red : BitVec 64 := Images.SG_PC_rc_red
def SG_PC_rc_done : BitVec 64 := Images.SG_PC_rc_done
def SG_PC_hout_red : BitVec 64 := Images.SG_PC_hout_red
def SG_PC_write_sig_node : BitVec 64 := Images.SG_PC_write_sig_node
def SG_PC_read_sig_node : BitVec 64 := Images.SG_PC_read_sig_node
def SG_PC_bgs_edge_guard : BitVec 64 := Images.SG_PC_bgs_edge_guard
def SG_PC_beg_full : BitVec 64 := Images.SG_PC_beg_full
def SG_PC_bgs_build_owner : BitVec 64 := Images.SG_PC_bgs_build_owner
def SG_PC_bbo_leaf_loop : BitVec 64 := Images.SG_PC_bbo_leaf_loop
def SG_PC_bbo_odd : BitVec 64 := Images.SG_PC_bbo_odd
def SG_PC_bbo_seed_ok : BitVec 64 := Images.SG_PC_bbo_seed_ok
def SG_PC_bbo_lg_go : BitVec 64 := Images.SG_PC_bbo_lg_go
def SG_PC_bbo_lf_done : BitVec 64 := Images.SG_PC_bbo_lf_done
def SG_PC_bbo_climb : BitVec 64 := Images.SG_PC_bbo_climb
def SG_PC_bbo_no_st : BitVec 64 := Images.SG_PC_bbo_no_st
def SG_PC_bbo_gl_go : BitVec 64 := Images.SG_PC_bbo_gl_go
def SG_PC_bbo_gr_go : BitVec 64 := Images.SG_PC_bbo_gr_go
def SG_PC_bbo_push : BitVec 64 := Images.SG_PC_bbo_push
def SG_PC_ht_build_tree : BitVec 64 := Images.SG_PC_ht_build_tree
def SG_PC_hbt_leaf_loop : BitVec 64 := Images.SG_PC_hbt_leaf_loop
def SG_PC_hbt_chain_loop : BitVec 64 := Images.SG_PC_hbt_chain_loop
def SG_PC_hbt_odd : BitVec 64 := Images.SG_PC_hbt_odd
def SG_PC_hbt_seed_ok : BitVec 64 := Images.SG_PC_hbt_seed_ok
def SG_PC_hbt_ci_done : BitVec 64 := Images.SG_PC_hbt_ci_done
def SG_PC_hbt_full_chain : BitVec 64 := Images.SG_PC_hbt_full_chain
def SG_PC_hbt_chain_done : BitVec 64 := Images.SG_PC_hbt_chain_done
def SG_PC_hbt_wl : BitVec 64 := Images.SG_PC_hbt_wl
def SG_PC_hbt_cp : BitVec 64 := Images.SG_PC_hbt_cp
def SG_PC_hbt_zp : BitVec 64 := Images.SG_PC_hbt_zp
def SG_PC_hbt_zp_done : BitVec 64 := Images.SG_PC_hbt_zp_done
def SG_PC_hbt_zero_leaf : BitVec 64 := Images.SG_PC_hbt_zero_leaf
def SG_PC_hbt_leaf_ready : BitVec 64 := Images.SG_PC_hbt_leaf_ready
def SG_PC_hbt_climb : BitVec 64 := Images.SG_PC_hbt_climb
def SG_PC_hbt_no_auth : BitVec 64 := Images.SG_PC_hbt_no_auth
def SG_PC_hbt_merge : BitVec 64 := Images.SG_PC_hbt_merge
def SG_PC_hbt_mhash : BitVec 64 := Images.SG_PC_hbt_mhash
def SG_PC_hbt_mh_go : BitVec 64 := Images.SG_PC_hbt_mh_go
def SG_PC_hbt_next_leaf : BitVec 64 := Images.SG_PC_hbt_next_leaf
def SG_PC_hbt_tree_done : BitVec 64 := Images.SG_PC_hbt_tree_done
def SG_PC_muladd_limbs : BitVec 64 := Images.SG_PC_muladd_limbs
def SG_PC_mal_loop : BitVec 64 := Images.SG_PC_mal_loop
def SG_PC_put_bits : BitVec 64 := Images.SG_PC_put_bits
def SG_PC_pack_sig : BitVec 64 := Images.SG_PC_pack_sig
def SG_PC_ps_z : BitVec 64 := Images.SG_PC_ps_z
def SG_PC_ps_hor : BitVec 64 := Images.SG_PC_ps_hor
def SG_PC_ps_hor_next : BitVec 64 := Images.SG_PC_ps_hor_next
def SG_PC_ps_ctr : BitVec 64 := Images.SG_PC_ps_ctr
def SG_PC_ps_lcp : BitVec 64 := Images.SG_PC_ps_lcp
def SG_PC_ps_walk : BitVec 64 := Images.SG_PC_ps_walk
def SG_PC_ps_r : BitVec 64 := Images.SG_PC_ps_r
def SG_PC_ps_next : BitVec 64 := Images.SG_PC_ps_next
def SG_PC_ps_cp : BitVec 64 := Images.SG_PC_ps_cp
def SG_PC_memo_hmsg : BitVec 64 := Images.SG_PC_memo_hmsg
def SG_PC_mh_skip : BitVec 64 := Images.SG_PC_mh_skip
def SG_PC_mh_ret : BitVec 64 := Images.SG_PC_mh_ret
def SG_PC_memo_reject : BitVec 64 := Images.SG_PC_memo_reject
def SG_PC_mr_set : BitVec 64 := Images.SG_PC_mr_set
def SG_PC_mr_done : BitVec 64 := Images.SG_PC_mr_done
def SG_PC_rej_cap : BitVec 64 := Images.SG_PC_rej_cap
def SG_PC_rc_inc : BitVec 64 := Images.SG_PC_rc_inc
def SG_PC_hbt_pad_leaf : BitVec 64 := Images.SG_PC_hbt_pad_leaf
def SG_PC_hpl_zero : BitVec 64 := Images.SG_PC_hpl_zero
def SG_PC_gamma_select : BitVec 64 := Images.SG_PC_gamma_select

def SG_IDX_start : Nat := 0
def SG_LEN_start : Nat := 300
def SG_PC_start : BitVec 64 := 0x1000#64
def SG_CODE_start : List (BitVec 32) := (signCode.drop 0).take 300
set_option maxRecDepth 10000 in
theorem codeAt_SG_start : CodeAt signImage SG_PC_start SG_CODE_start :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_start.toNat - 0x1000) / 4)).take SG_CODE_start.length =
        SG_CODE_start from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_init_tables : Nat := 300
def SG_LEN_init_tables : Nat := 171
def SG_CODE_init_tables : List (BitVec 32) := (signCode.drop 300).take 171
set_option maxRecDepth 10000 in
theorem codeAt_SG_init_tables : CodeAt signImage SG_PC_init_tables SG_CODE_init_tables :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_init_tables.toNat - 0x1000) / 4)).take SG_CODE_init_tables.length =
        SG_CODE_init_tables from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_build_dp : Nat := 471
def SG_LEN_bgs_build_dp : Nat := 41
def SG_CODE_bgs_build_dp : List (BitVec 32) := (signCode.drop 471).take 41
set_option maxRecDepth 10000 in
theorem codeAt_SG_bgs_build_dp : CodeAt signImage SG_PC_bgs_build_dp SG_CODE_bgs_build_dp :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_build_dp.toNat - 0x1000) / 4)).take SG_CODE_bgs_build_dp.length =
        SG_CODE_bgs_build_dp from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_unrank : Nat := 512
def SG_LEN_bgs_unrank : Nat := 31
def SG_CODE_bgs_unrank : List (BitVec 32) := (signCode.drop 512).take 31
set_option maxRecDepth 10000 in
theorem codeAt_SG_bgs_unrank : CodeAt signImage SG_PC_bgs_unrank SG_CODE_bgs_unrank :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_unrank.toNat - 0x1000) / 4)).take SG_CODE_bgs_unrank.length =
        SG_CODE_bgs_unrank from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_check_hmsg : Nat := 543
def SG_LEN_bgs_check_hmsg : Nat := 40
def SG_CODE_bgs_check_hmsg : List (BitVec 32) := (signCode.drop 543).take 40
set_option maxRecDepth 10000 in
theorem codeAt_SG_bgs_check_hmsg : CodeAt signImage SG_PC_bgs_check_hmsg SG_CODE_bgs_check_hmsg :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_check_hmsg.toNat - 0x1000) / 4)).take SG_CODE_bgs_check_hmsg.length =
        SG_CODE_bgs_check_hmsg from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_extract_ranks : Nat := 583
def SG_LEN_bgs_extract_ranks : Nat := 52
def SG_CODE_bgs_extract_ranks : List (BitVec 32) := (signCode.drop 583).take 52
set_option maxRecDepth 10000 in
theorem codeAt_SG_bgs_extract_ranks : CodeAt signImage SG_PC_bgs_extract_ranks SG_CODE_bgs_extract_ranks :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_extract_ranks.toNat - 0x1000) / 4)).take SG_CODE_bgs_extract_ranks.length =
        SG_CODE_bgs_extract_ranks from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_decode_wots : Nat := 635
def SG_LEN_decode_wots : Nat := 72
def SG_CODE_decode_wots : List (BitVec 32) := (signCode.drop 635).take 72
set_option maxRecDepth 10000 in
theorem codeAt_SG_decode_wots : CodeAt signImage SG_PC_decode_wots SG_CODE_decode_wots :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_decode_wots.toNat - 0x1000) / 4)).take SG_CODE_decode_wots.length =
        SG_CODE_decode_wots from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_run_chain : Nat := 707
def SG_LEN_run_chain : Nat := 40
def SG_CODE_run_chain : List (BitVec 32) := (signCode.drop 707).take 40
set_option maxRecDepth 10000 in
theorem codeAt_SG_run_chain : CodeAt signImage SG_PC_run_chain SG_CODE_run_chain :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_run_chain.toNat - 0x1000) / 4)).take SG_CODE_run_chain.length =
        SG_CODE_run_chain from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_hout_red : Nat := 747
def SG_LEN_hout_red : Nat := 15
def SG_CODE_hout_red : List (BitVec 32) := (signCode.drop 747).take 15
set_option maxRecDepth 10000 in
theorem codeAt_SG_hout_red : CodeAt signImage SG_PC_hout_red SG_CODE_hout_red :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_hout_red.toNat - 0x1000) / 4)).take SG_CODE_hout_red.length =
        SG_CODE_hout_red from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_write_sig_node : Nat := 762
def SG_LEN_write_sig_node : Nat := 7
def SG_CODE_write_sig_node : List (BitVec 32) := (signCode.drop 762).take 7
set_option maxRecDepth 10000 in
theorem codeAt_SG_write_sig_node : CodeAt signImage SG_PC_write_sig_node SG_CODE_write_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_write_sig_node.toNat - 0x1000) / 4)).take SG_CODE_write_sig_node.length =
        SG_CODE_write_sig_node from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_read_sig_node : Nat := 769
def SG_LEN_read_sig_node : Nat := 7
def SG_CODE_read_sig_node : List (BitVec 32) := (signCode.drop 769).take 7
set_option maxRecDepth 10000 in
theorem codeAt_SG_read_sig_node : CodeAt signImage SG_PC_read_sig_node SG_CODE_read_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_read_sig_node.toNat - 0x1000) / 4)).take SG_CODE_read_sig_node.length =
        SG_CODE_read_sig_node from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_edge_guard : Nat := 776
def SG_LEN_bgs_edge_guard : Nat := 33
def SG_CODE_bgs_edge_guard : List (BitVec 32) := (signCode.drop 776).take 33
set_option maxRecDepth 10000 in
theorem codeAt_SG_bgs_edge_guard : CodeAt signImage SG_PC_bgs_edge_guard SG_CODE_bgs_edge_guard :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_edge_guard.toNat - 0x1000) / 4)).take SG_CODE_bgs_edge_guard.length =
        SG_CODE_bgs_edge_guard from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_build_owner : Nat := 809
def SG_LEN_bgs_build_owner : Nat := 237
def SG_CODE_bgs_build_owner : List (BitVec 32) := (signCode.drop 809).take 237
set_option maxRecDepth 10000 in
theorem codeAt_SG_bgs_build_owner : CodeAt signImage SG_PC_bgs_build_owner SG_CODE_bgs_build_owner :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_build_owner.toNat - 0x1000) / 4)).take SG_CODE_bgs_build_owner.length =
        SG_CODE_bgs_build_owner from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_ht_build_tree : Nat := 1046
def SG_LEN_ht_build_tree : Nat := 240
def SG_CODE_ht_build_tree : List (BitVec 32) := (signCode.drop 1046).take 240
set_option maxRecDepth 10000 in
theorem codeAt_SG_ht_build_tree : CodeAt signImage SG_PC_ht_build_tree SG_CODE_ht_build_tree :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_ht_build_tree.toNat - 0x1000) / 4)).take SG_CODE_ht_build_tree.length =
        SG_CODE_ht_build_tree from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_muladd_limbs : Nat := 1286
def SG_LEN_muladd_limbs : Nat := 12
def SG_CODE_muladd_limbs : List (BitVec 32) := (signCode.drop 1286).take 12
set_option maxRecDepth 10000 in
theorem codeAt_SG_muladd_limbs : CodeAt signImage SG_PC_muladd_limbs SG_CODE_muladd_limbs :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_muladd_limbs.toNat - 0x1000) / 4)).take SG_CODE_muladd_limbs.length =
        SG_CODE_muladd_limbs from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_put_bits : Nat := 1298
def SG_LEN_put_bits : Nat := 20
def SG_CODE_put_bits : List (BitVec 32) := (signCode.drop 1298).take 20
set_option maxRecDepth 10000 in
theorem codeAt_SG_put_bits : CodeAt signImage SG_PC_put_bits SG_CODE_put_bits :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_put_bits.toNat - 0x1000) / 4)).take SG_CODE_put_bits.length =
        SG_CODE_put_bits from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_pack_sig : Nat := 1318
def SG_LEN_pack_sig : Nat := 95
def SG_CODE_pack_sig : List (BitVec 32) := (signCode.drop 1318).take 95
set_option maxRecDepth 10000 in
theorem codeAt_SG_pack_sig : CodeAt signImage SG_PC_pack_sig SG_CODE_pack_sig :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_pack_sig.toNat - 0x1000) / 4)).take SG_CODE_pack_sig.length =
        SG_CODE_pack_sig from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_memo_hmsg : Nat := 1413
def SG_LEN_memo_hmsg : Nat := 48
def SG_CODE_memo_hmsg : List (BitVec 32) := (signCode.drop 1413).take 48
set_option maxRecDepth 10000 in
theorem codeAt_SG_memo_hmsg : CodeAt signImage SG_PC_memo_hmsg SG_CODE_memo_hmsg :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_memo_hmsg.toNat - 0x1000) / 4)).take SG_CODE_memo_hmsg.length =
        SG_CODE_memo_hmsg from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_hbt_pad_leaf : Nat := 1461
def SG_LEN_hbt_pad_leaf : Nat := 40
def SG_CODE_hbt_pad_leaf : List (BitVec 32) := (signCode.drop 1461).take 40
set_option maxRecDepth 10000 in
theorem codeAt_SG_hbt_pad_leaf : CodeAt signImage SG_PC_hbt_pad_leaf SG_CODE_hbt_pad_leaf :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_hbt_pad_leaf.toNat - 0x1000) / 4)).take SG_CODE_hbt_pad_leaf.length =
        SG_CODE_hbt_pad_leaf from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_gamma_select : Nat := 1501
def SG_LEN_gamma_select : Nat := 22
def SG_CODE_gamma_select : List (BitVec 32) := (signCode.drop 1501).take 22
set_option maxRecDepth 10000 in
theorem codeAt_SG_gamma_select : CodeAt signImage SG_PC_gamma_select SG_CODE_gamma_select :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_gamma_select.toNat - 0x1000) / 4)).take SG_CODE_gamma_select.length =
        SG_CODE_gamma_select from rfl) ▸ List.take_prefix _ _⟩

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
def SG_CALL_start_bgs_unrank : Nat := 105
def SG_CALLPC_start_bgs_unrank : BitVec 64 := 0x11a4#64
def SG_CALL_start_bgs_build_owner : Nat := 129
def SG_CALLPC_start_bgs_build_owner : BitVec 64 := 0x1204#64
def SG_CALL_start_write_sig_node_2 : Nat := 156
def SG_CALLPC_start_write_sig_node_2 : BitVec 64 := 0x1270#64
def SG_CALL_start_hout_red : Nat := 194
def SG_CALLPC_start_hout_red : BitVec 64 := 0x1308#64
def SG_CALL_start_decode_wots : Nat := 270
def SG_CALLPC_start_decode_wots : BitVec 64 := 0x1438#64
def SG_CALL_start_ht_build_tree : Nat := 291
def SG_CALLPC_start_ht_build_tree : BitVec 64 := 0x148c#64
def SG_CALL_start_pack_sig : Nat := 296
def SG_CALLPC_start_pack_sig : BitVec 64 := 0x14a0#64
def SG_CALL_bgs_edge_guard_run_chain_1 : Nat := 790
def SG_CALLPC_bgs_edge_guard_run_chain_1 : BitVec 64 := 0x1c58#64
def SG_CALL_bgs_edge_guard_write_sig_node : Nat := 792
def SG_CALLPC_bgs_edge_guard_write_sig_node : BitVec 64 := 0x1c60#64
def SG_CALL_bgs_edge_guard_run_chain_2 : Nat := 798
def SG_CALLPC_bgs_edge_guard_run_chain_2 : BitVec 64 := 0x1c78#64
def SG_CALL_bgs_edge_guard_run_chain_3 : Nat := 805
def SG_CALLPC_bgs_edge_guard_run_chain_3 : BitVec 64 := 0x1c94#64
def SG_CALL_bgs_build_owner_bgs_edge_guard_1 : Nat := 878
def SG_CALLPC_bgs_build_owner_bgs_edge_guard_1 : BitVec 64 := 0x1db8#64
def SG_CALL_bgs_build_owner_hout_red_1 : Nat := 916
def SG_CALLPC_bgs_build_owner_hout_red_1 : BitVec 64 := 0x1e50#64
def SG_CALL_bgs_build_owner_bgs_edge_guard_2 : Nat := 958
def SG_CALLPC_bgs_build_owner_bgs_edge_guard_2 : BitVec 64 := 0x1ef8#64
def SG_CALL_bgs_build_owner_bgs_edge_guard_3 : Nat := 988
def SG_CALLPC_bgs_build_owner_bgs_edge_guard_3 : BitVec 64 := 0x1f70#64
def SG_CALL_bgs_build_owner_hout_red_2 : Nat := 1025
def SG_CALLPC_bgs_build_owner_hout_red_2 : BitVec 64 := 0x2004#64
def SG_CALL_ht_build_tree_run_chain_1 : Nat := 1121
def SG_CALLPC_ht_build_tree_run_chain_1 : BitVec 64 := 0x2184#64
def SG_CALL_ht_build_tree_write_sig_node_1 : Nat := 1129
def SG_CALLPC_ht_build_tree_write_sig_node_1 : BitVec 64 := 0x21a4#64
def SG_CALL_ht_build_tree_run_chain_2 : Nat := 1139
def SG_CALLPC_ht_build_tree_run_chain_2 : BitVec 64 := 0x21cc#64
def SG_CALL_ht_build_tree_run_chain_3 : Nat := 1143
def SG_CALLPC_ht_build_tree_run_chain_3 : BitVec 64 := 0x21dc#64
def SG_CALL_ht_build_tree_hout_red_1 : Nat := 1191
def SG_CALLPC_ht_build_tree_hout_red_1 : BitVec 64 := 0x229c#64
def SG_CALL_ht_build_tree_write_sig_node_2 : Nat := 1204
def SG_CALLPC_ht_build_tree_write_sig_node_2 : BitVec 64 := 0x22d0#64
def SG_CALL_ht_build_tree_hout_red_2 : Nat := 1274
def SG_CALLPC_ht_build_tree_hout_red_2 : BitVec 64 := 0x23e8#64
def SG_CALL_pack_sig_read_sig_node_1 : Nat := 1331
def SG_CALLPC_pack_sig_read_sig_node_1 : BitVec 64 := 0x24cc#64
def SG_CALL_pack_sig_muladd_limbs_1 : Nat := 1345
def SG_CALLPC_pack_sig_muladd_limbs_1 : BitVec 64 := 0x2504#64
def SG_CALL_pack_sig_muladd_limbs_2 : Nat := 1359
def SG_CALLPC_pack_sig_muladd_limbs_2 : BitVec 64 := 0x253c#64
def SG_CALL_pack_sig_read_sig_node_2 : Nat := 1376
def SG_CALLPC_pack_sig_read_sig_node_2 : BitVec 64 := 0x2580#64
def SG_CALL_pack_sig_put_bits_1 : Nat := 1380
def SG_CALLPC_pack_sig_put_bits_1 : BitVec 64 := 0x2590#64
def SG_CALL_pack_sig_put_bits_2 : Nat := 1389
def SG_CALLPC_pack_sig_put_bits_2 : BitVec 64 := 0x25b4#64
def SG_CALL_pack_sig_put_bits_3 : Nat := 1396
def SG_CALLPC_pack_sig_put_bits_3 : BitVec 64 := 0x25d0#64
def SG_CALL_memo_hmsg_bgs_check_hmsg : Nat := 1414
def SG_CALLPC_memo_hmsg_bgs_check_hmsg : BitVec 64 := 0x2618#64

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
theorem SG_PC_ps_z_eq_images : SG_PC_ps_z = Images.SG_PC_ps_z := rfl
theorem SG_PC_ps_hor_eq_images : SG_PC_ps_hor = Images.SG_PC_ps_hor := rfl
theorem SG_PC_ps_hor_next_eq_images : SG_PC_ps_hor_next = Images.SG_PC_ps_hor_next := rfl
theorem SG_PC_ps_ctr_eq_images : SG_PC_ps_ctr = Images.SG_PC_ps_ctr := rfl
theorem SG_PC_ps_lcp_eq_images : SG_PC_ps_lcp = Images.SG_PC_ps_lcp := rfl
theorem SG_PC_ps_walk_eq_images : SG_PC_ps_walk = Images.SG_PC_ps_walk := rfl
theorem SG_PC_ps_r_eq_images : SG_PC_ps_r = Images.SG_PC_ps_r := rfl
theorem SG_PC_ps_next_eq_images : SG_PC_ps_next = Images.SG_PC_ps_next := rfl
theorem SG_PC_ps_cp_eq_images : SG_PC_ps_cp = Images.SG_PC_ps_cp := rfl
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
theorem SG_PC_gamma_select_eq_images : SG_PC_gamma_select = Images.SG_PC_gamma_select := rfl

/-! ## `verify` -/

def VR_WORDS : Nat := 1191

set_option maxRecDepth 10000 in
theorem VR_WORDS_eq : verifyCode.length = VR_WORDS := rfl

def VR_PC_ver_bgs_layer : BitVec 64 := Images.VR_PC_ver_bgs_layer
def VR_PC_vbl_top : BitVec 64 := Images.VR_PC_vbl_top
def VR_PC_vbl_lf : BitVec 64 := Images.VR_PC_vbl_lf
def VR_PC_vbl_lh_done : BitVec 64 := Images.VR_PC_vbl_lh_done
def VR_PC_ver_bgs_climb : BitVec 64 := Images.VR_PC_ver_bgs_climb
def VR_PC_vbc_right : BitVec 64 := Images.VR_PC_vbc_right
def VR_PC_vbc_hdr : BitVec 64 := Images.VR_PC_vbc_hdr
def VR_PC_ver_u_loop : BitVec 64 := Images.VR_PC_ver_u_loop
def VR_PC_vu_go : BitVec 64 := Images.VR_PC_vu_go
def VR_PC_vu_right : BitVec 64 := Images.VR_PC_vu_right
def VR_PC_vu_hdr : BitVec 64 := Images.VR_PC_vu_hdr
def VR_PC_vu_done : BitVec 64 := Images.VR_PC_vu_done
def VR_PC_ver_ht_loop : BitVec 64 := Images.VR_PC_ver_ht_loop
def VR_PC_ver_fail : BitVec 64 := Images.VR_PC_ver_fail
def VR_PC_init_tables : BitVec 64 := Images.VR_PC_init_tables
def VR_PC_bgs_build_dp : BitVec 64 := Images.VR_PC_bgs_build_dp
def VR_PC_bdp_z : BitVec 64 := Images.VR_PC_bdp_z
def VR_PC_bdp_m : BitVec 64 := Images.VR_PC_bdp_m
def VR_PC_bdp_s : BitVec 64 := Images.VR_PC_bdp_s
def VR_PC_bdp_d : BitVec 64 := Images.VR_PC_bdp_d
def VR_PC_bdp_d_end : BitVec 64 := Images.VR_PC_bdp_d_end
def VR_PC_bgs_unrank : BitVec 64 := Images.VR_PC_bgs_unrank
def VR_PC_bu_j : BitVec 64 := Images.VR_PC_bu_j
def VR_PC_bu_d : BitVec 64 := Images.VR_PC_bu_d
def VR_PC_bu_found : BitVec 64 := Images.VR_PC_bu_found
def VR_PC_bgs_check_hmsg : BitVec 64 := Images.VR_PC_bgs_check_hmsg
def VR_PC_bch_fail : BitVec 64 := Images.VR_PC_bch_fail
def VR_PC_bgs_extract_ranks : BitVec 64 := Images.VR_PC_bgs_extract_ranks
def VR_PC_ber_l0 : BitVec 64 := Images.VR_PC_ber_l0
def VR_PC_ber_l1 : BitVec 64 := Images.VR_PC_ber_l1
def VR_PC_ber_m : BitVec 64 := Images.VR_PC_ber_m
def VR_PC_decode_wots : BitVec 64 := Images.VR_PC_decode_wots
def VR_PC_dw_lim_ok : BitVec 64 := Images.VR_PC_dw_lim_ok
def VR_PC_dw_red : BitVec 64 := Images.VR_PC_dw_red
def VR_PC_dw_red_ns : BitVec 64 := Images.VR_PC_dw_red_ns
def VR_PC_dw_red_done : BitVec 64 := Images.VR_PC_dw_red_done
def VR_PC_dw_loop0 : BitVec 64 := Images.VR_PC_dw_loop0
def VR_PC_dw_n0 : BitVec 64 := Images.VR_PC_dw_n0
def VR_PC_dw_loop1 : BitVec 64 := Images.VR_PC_dw_loop1
def VR_PC_dw_n1 : BitVec 64 := Images.VR_PC_dw_n1
def VR_PC_dw_fail : BitVec 64 := Images.VR_PC_dw_fail
def VR_PC_run_chain : BitVec 64 := Images.VR_PC_run_chain
def VR_PC_rc_loop : BitVec 64 := Images.VR_PC_rc_loop
def VR_PC_rc_red : BitVec 64 := Images.VR_PC_rc_red
def VR_PC_rc_done : BitVec 64 := Images.VR_PC_rc_done
def VR_PC_hout_red : BitVec 64 := Images.VR_PC_hout_red
def VR_PC_write_sig_node : BitVec 64 := Images.VR_PC_write_sig_node
def VR_PC_read_sig_node : BitVec 64 := Images.VR_PC_read_sig_node
def VR_PC_ht_ver_tree : BitVec 64 := Images.VR_PC_ht_ver_tree
def VR_PC_hvt_chain_loop : BitVec 64 := Images.VR_PC_hvt_chain_loop
def VR_PC_hvt_ci_done : BitVec 64 := Images.VR_PC_hvt_ci_done
def VR_PC_hvt_cp : BitVec 64 := Images.VR_PC_hvt_cp
def VR_PC_hvt_zp : BitVec 64 := Images.VR_PC_hvt_zp
def VR_PC_hvt_zp_done : BitVec 64 := Images.VR_PC_hvt_zp_done
def VR_PC_hvt_auth_loop : BitVec 64 := Images.VR_PC_hvt_auth_loop
def VR_PC_hvt_go : BitVec 64 := Images.VR_PC_hvt_go
def VR_PC_hvt_cur_right : BitVec 64 := Images.VR_PC_hvt_cur_right
def VR_PC_hvt_hdr : BitVec 64 := Images.VR_PC_hvt_hdr
def VR_PC_hvt_done : BitVec 64 := Images.VR_PC_hvt_done
def VR_PC_store_child : BitVec 64 := Images.VR_PC_store_child
def VR_PC_sc_right : BitVec 64 := Images.VR_PC_sc_right
def VR_PC_get_bits : BitVec 64 := Images.VR_PC_get_bits
def VR_PC_divmod_limbs : BitVec 64 := Images.VR_PC_divmod_limbs
def VR_PC_dml_loop : BitVec 64 := Images.VR_PC_dml_loop
def VR_PC_unpack_sig : BitVec 64 := Images.VR_PC_unpack_sig
def VR_PC_us_lcp : BitVec 64 := Images.VR_PC_us_lcp
def VR_PC_us_ctr : BitVec 64 := Images.VR_PC_us_ctr
def VR_PC_us_chunk0 : BitVec 64 := Images.VR_PC_us_chunk0
def VR_PC_us_split0 : BitVec 64 := Images.VR_PC_us_split0
def VR_PC_us_chunk1 : BitVec 64 := Images.VR_PC_us_chunk1
def VR_PC_us_split1 : BitVec 64 := Images.VR_PC_us_split1
def VR_PC_us_zq : BitVec 64 := Images.VR_PC_us_zq
def VR_PC_us_walk : BitVec 64 := Images.VR_PC_us_walk
def VR_PC_us_r : BitVec 64 := Images.VR_PC_us_r
def VR_PC_us_put : BitVec 64 := Images.VR_PC_us_put
def VR_PC_us_fail : BitVec 64 := Images.VR_PC_us_fail
def VR_PC_us_ret : BitVec 64 := Images.VR_PC_us_ret
def VR_PC_gamma_select : BitVec 64 := Images.VR_PC_gamma_select
def VR_PC_gc_vgate : BitVec 64 := Images.VR_PC_gc_vgate
def VR_PC_gc_vf180 : BitVec 64 := Images.VR_PC_gc_vf180

def VR_IDX_start : Nat := 0
def VR_LEN_start : Nat := 336
def VR_PC_start : BitVec 64 := 0x1000#64
def VR_CODE_start : List (BitVec 32) := (verifyCode.drop 0).take 336
set_option maxRecDepth 10000 in
theorem codeAt_VR_start : CodeAt verifyImage VR_PC_start VR_CODE_start :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_start.toNat - 0x1000) / 4)).take VR_CODE_start.length =
        VR_CODE_start from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_init_tables : Nat := 336
def VR_LEN_init_tables : Nat := 171
def VR_CODE_init_tables : List (BitVec 32) := (verifyCode.drop 336).take 171
set_option maxRecDepth 10000 in
theorem codeAt_VR_init_tables : CodeAt verifyImage VR_PC_init_tables VR_CODE_init_tables :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_init_tables.toNat - 0x1000) / 4)).take VR_CODE_init_tables.length =
        VR_CODE_init_tables from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_build_dp : Nat := 507
def VR_LEN_bgs_build_dp : Nat := 41
def VR_CODE_bgs_build_dp : List (BitVec 32) := (verifyCode.drop 507).take 41
set_option maxRecDepth 10000 in
theorem codeAt_VR_bgs_build_dp : CodeAt verifyImage VR_PC_bgs_build_dp VR_CODE_bgs_build_dp :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_build_dp.toNat - 0x1000) / 4)).take VR_CODE_bgs_build_dp.length =
        VR_CODE_bgs_build_dp from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_unrank : Nat := 548
def VR_LEN_bgs_unrank : Nat := 31
def VR_CODE_bgs_unrank : List (BitVec 32) := (verifyCode.drop 548).take 31
set_option maxRecDepth 10000 in
theorem codeAt_VR_bgs_unrank : CodeAt verifyImage VR_PC_bgs_unrank VR_CODE_bgs_unrank :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_unrank.toNat - 0x1000) / 4)).take VR_CODE_bgs_unrank.length =
        VR_CODE_bgs_unrank from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_check_hmsg : Nat := 579
def VR_LEN_bgs_check_hmsg : Nat := 40
def VR_CODE_bgs_check_hmsg : List (BitVec 32) := (verifyCode.drop 579).take 40
set_option maxRecDepth 10000 in
theorem codeAt_VR_bgs_check_hmsg : CodeAt verifyImage VR_PC_bgs_check_hmsg VR_CODE_bgs_check_hmsg :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_check_hmsg.toNat - 0x1000) / 4)).take VR_CODE_bgs_check_hmsg.length =
        VR_CODE_bgs_check_hmsg from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_extract_ranks : Nat := 619
def VR_LEN_bgs_extract_ranks : Nat := 52
def VR_CODE_bgs_extract_ranks : List (BitVec 32) := (verifyCode.drop 619).take 52
set_option maxRecDepth 10000 in
theorem codeAt_VR_bgs_extract_ranks : CodeAt verifyImage VR_PC_bgs_extract_ranks VR_CODE_bgs_extract_ranks :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_extract_ranks.toNat - 0x1000) / 4)).take VR_CODE_bgs_extract_ranks.length =
        VR_CODE_bgs_extract_ranks from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_decode_wots : Nat := 671
def VR_LEN_decode_wots : Nat := 72
def VR_CODE_decode_wots : List (BitVec 32) := (verifyCode.drop 671).take 72
set_option maxRecDepth 10000 in
theorem codeAt_VR_decode_wots : CodeAt verifyImage VR_PC_decode_wots VR_CODE_decode_wots :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_decode_wots.toNat - 0x1000) / 4)).take VR_CODE_decode_wots.length =
        VR_CODE_decode_wots from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_run_chain : Nat := 743
def VR_LEN_run_chain : Nat := 40
def VR_CODE_run_chain : List (BitVec 32) := (verifyCode.drop 743).take 40
set_option maxRecDepth 10000 in
theorem codeAt_VR_run_chain : CodeAt verifyImage VR_PC_run_chain VR_CODE_run_chain :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_run_chain.toNat - 0x1000) / 4)).take VR_CODE_run_chain.length =
        VR_CODE_run_chain from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_hout_red : Nat := 783
def VR_LEN_hout_red : Nat := 15
def VR_CODE_hout_red : List (BitVec 32) := (verifyCode.drop 783).take 15
set_option maxRecDepth 10000 in
theorem codeAt_VR_hout_red : CodeAt verifyImage VR_PC_hout_red VR_CODE_hout_red :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_hout_red.toNat - 0x1000) / 4)).take VR_CODE_hout_red.length =
        VR_CODE_hout_red from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_write_sig_node : Nat := 798
def VR_LEN_write_sig_node : Nat := 7
def VR_CODE_write_sig_node : List (BitVec 32) := (verifyCode.drop 798).take 7
set_option maxRecDepth 10000 in
theorem codeAt_VR_write_sig_node : CodeAt verifyImage VR_PC_write_sig_node VR_CODE_write_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_write_sig_node.toNat - 0x1000) / 4)).take VR_CODE_write_sig_node.length =
        VR_CODE_write_sig_node from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_read_sig_node : Nat := 805
def VR_LEN_read_sig_node : Nat := 7
def VR_CODE_read_sig_node : List (BitVec 32) := (verifyCode.drop 805).take 7
set_option maxRecDepth 10000 in
theorem codeAt_VR_read_sig_node : CodeAt verifyImage VR_PC_read_sig_node VR_CODE_read_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_read_sig_node.toNat - 0x1000) / 4)).take VR_CODE_read_sig_node.length =
        VR_CODE_read_sig_node from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_ht_ver_tree : Nat := 812
def VR_LEN_ht_ver_tree : Nat := 131
def VR_CODE_ht_ver_tree : List (BitVec 32) := (verifyCode.drop 812).take 131
set_option maxRecDepth 10000 in
theorem codeAt_VR_ht_ver_tree : CodeAt verifyImage VR_PC_ht_ver_tree VR_CODE_ht_ver_tree :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_ht_ver_tree.toNat - 0x1000) / 4)).take VR_CODE_ht_ver_tree.length =
        VR_CODE_ht_ver_tree from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_store_child : Nat := 943
def VR_LEN_store_child : Nat := 17
def VR_CODE_store_child : List (BitVec 32) := (verifyCode.drop 943).take 17
set_option maxRecDepth 10000 in
theorem codeAt_VR_store_child : CodeAt verifyImage VR_PC_store_child VR_CODE_store_child :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_store_child.toNat - 0x1000) / 4)).take VR_CODE_store_child.length =
        VR_CODE_store_child from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_get_bits : Nat := 960
def VR_LEN_get_bits : Nat := 15
def VR_CODE_get_bits : List (BitVec 32) := (verifyCode.drop 960).take 15
set_option maxRecDepth 10000 in
theorem codeAt_VR_get_bits : CodeAt verifyImage VR_PC_get_bits VR_CODE_get_bits :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_get_bits.toNat - 0x1000) / 4)).take VR_CODE_get_bits.length =
        VR_CODE_get_bits from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_divmod_limbs : Nat := 975
def VR_LEN_divmod_limbs : Nat := 15
def VR_CODE_divmod_limbs : List (BitVec 32) := (verifyCode.drop 975).take 15
set_option maxRecDepth 10000 in
theorem codeAt_VR_divmod_limbs : CodeAt verifyImage VR_PC_divmod_limbs VR_CODE_divmod_limbs :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_divmod_limbs.toNat - 0x1000) / 4)).take VR_CODE_divmod_limbs.length =
        VR_CODE_divmod_limbs from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_unpack_sig : Nat := 990
def VR_LEN_unpack_sig : Nat := 134
def VR_CODE_unpack_sig : List (BitVec 32) := (verifyCode.drop 990).take 134
set_option maxRecDepth 10000 in
theorem codeAt_VR_unpack_sig : CodeAt verifyImage VR_PC_unpack_sig VR_CODE_unpack_sig :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_unpack_sig.toNat - 0x1000) / 4)).take VR_CODE_unpack_sig.length =
        VR_CODE_unpack_sig from rfl) ▸ List.take_prefix _ _⟩

/-- Gate carry: `vgate` stub (verify words `1156..1175`). -/
def VR_IDX_gc_vgate : Nat := 1156
def VR_LEN_gc_vgate : Nat := 20
def VR_CODE_gc_vgate : List (BitVec 32) := (verifyCode.drop 1156).take 20
set_option maxRecDepth 10000 in
theorem codeAt_VR_gc_vgate : CodeAt verifyImage VR_PC_gc_vgate VR_CODE_gc_vgate :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_gc_vgate.toNat - 0x1000) / 4)).take VR_CODE_gc_vgate.length =
        VR_CODE_gc_vgate from rfl) ▸ List.take_prefix _ _⟩

/-- Gate carry: `vf180` stub (verify words `1176..1190`). -/
def VR_IDX_gc_vf180 : Nat := 1176
def VR_LEN_gc_vf180 : Nat := 15
def VR_CODE_gc_vf180 : List (BitVec 32) := (verifyCode.drop 1176).take 15
set_option maxRecDepth 10000 in
theorem codeAt_VR_gc_vf180 : CodeAt verifyImage VR_PC_gc_vf180 VR_CODE_gc_vf180 :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_gc_vf180.toNat - 0x1000) / 4)).take VR_CODE_gc_vf180.length =
        VR_CODE_gc_vf180 from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_retry_counter : Nat := 1124
def VR_LEN_retry_counter : Nat := 10
def VR_PC_retry_counter : BitVec 64 := 0x2190#64
def VR_CODE_retry_counter : List (BitVec 32) := (verifyCode.drop 1124).take 10
set_option maxRecDepth 10000 in
theorem codeAt_VR_retry_counter : CodeAt verifyImage VR_PC_retry_counter VR_CODE_retry_counter :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_retry_counter.toNat - 0x1000) / 4)).take VR_CODE_retry_counter.length =
        VR_CODE_retry_counter from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_gamma_select : Nat := 1134
def VR_LEN_gamma_select : Nat := 22
def VR_CODE_gamma_select : List (BitVec 32) := (verifyCode.drop 1134).take 22
set_option maxRecDepth 10000 in
theorem codeAt_VR_gamma_select : CodeAt verifyImage VR_PC_gamma_select VR_CODE_gamma_select :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_gamma_select.toNat - 0x1000) / 4)).take VR_CODE_gamma_select.length =
        VR_CODE_gamma_select from rfl) ▸ List.take_prefix _ _⟩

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
def VR_CALL_start_bgs_unrank : Nat := 49
def VR_CALLPC_start_bgs_unrank : BitVec 64 := 0x10c4#64
def VR_CALL_start_read_sig_node_2 : Nat := 68
def VR_CALLPC_start_read_sig_node_2 : BitVec 64 := 0x1110#64
def VR_CALL_start_run_chain_1 : Nat := 86
def VR_CALLPC_start_run_chain_1 : BitVec 64 := 0x1158#64
def VR_CALL_start_hout_red_1 : Nat := 112
def VR_CALLPC_start_hout_red_1 : BitVec 64 := 0x11c0#64
def VR_CALL_start_run_chain_2 : Nat := 131
def VR_CALLPC_start_run_chain_2 : BitVec 64 := 0x120c#64
def VR_CALL_start_read_sig_node_3 : Nat := 136
def VR_CALLPC_start_read_sig_node_3 : BitVec 64 := 0x1220#64
def VR_CALL_start_run_chain_3 : Nat := 155
def VR_CALLPC_start_run_chain_3 : BitVec 64 := 0x126c#64
def VR_CALL_start_hout_red_2 : Nat := 194
def VR_CALLPC_start_hout_red_2 : BitVec 64 := 0x1308#64
def VR_CALL_start_read_sig_node_4 : Nat := 207
def VR_CALLPC_start_read_sig_node_4 : BitVec 64 := 0x133c#64
def VR_CALL_start_store_child : Nat := 214
def VR_CALLPC_start_store_child : BitVec 64 := 0x1358#64
def VR_CALL_start_hout_red_3 : Nat := 251
def VR_CALLPC_start_hout_red_3 : BitVec 64 := 0x13ec#64
def VR_CALL_start_decode_wots : Nat := 310
def VR_CALLPC_start_decode_wots : BitVec 64 := 0x14d8#64
def VR_CALL_start_ht_ver_tree : Nat := 318
def VR_CALLPC_start_ht_ver_tree : BitVec 64 := 0x14f8#64
def VR_CALL_ht_ver_tree_read_sig_node_1 : Nat := 826
def VR_CALLPC_ht_ver_tree_read_sig_node_1 : BitVec 64 := 0x1ce8#64
def VR_CALL_ht_ver_tree_run_chain : Nat := 838
def VR_CALLPC_ht_ver_tree_run_chain : BitVec 64 := 0x1d18#64
def VR_CALL_ht_ver_tree_hout_red_1 : Nat := 883
def VR_CALLPC_ht_ver_tree_hout_red_1 : BitVec 64 := 0x1dcc#64
def VR_CALL_ht_ver_tree_read_sig_node_2 : Nat := 890
def VR_CALLPC_ht_ver_tree_read_sig_node_2 : BitVec 64 := 0x1de8#64
def VR_CALL_ht_ver_tree_store_child : Nat := 896
def VR_CALLPC_ht_ver_tree_store_child : BitVec 64 := 0x1e00#64
def VR_CALL_ht_ver_tree_hout_red_2 : Nat := 935
def VR_CALLPC_ht_ver_tree_hout_red_2 : BitVec 64 := 0x1e9c#64
def VR_CALL_unpack_sig_get_bits_1 : Nat := 995
def VR_CALLPC_unpack_sig_get_bits_1 : BitVec 64 := 0x1f8c#64
def VR_CALL_unpack_sig_get_bits_2 : Nat := 1009
def VR_CALLPC_unpack_sig_get_bits_2 : BitVec 64 := 0x1fc4#64
def VR_CALL_unpack_sig_divmod_limbs_1 : Nat := 1019
def VR_CALLPC_unpack_sig_divmod_limbs_1 : BitVec 64 := 0x1fec#64
def VR_CALL_unpack_sig_divmod_limbs_2 : Nat := 1033
def VR_CALLPC_unpack_sig_divmod_limbs_2 : BitVec 64 := 0x2024#64
def VR_CALL_unpack_sig_divmod_limbs_3 : Nat := 1051
def VR_CALLPC_unpack_sig_divmod_limbs_3 : BitVec 64 := 0x206c#64
def VR_CALL_unpack_sig_get_bits_3 : Nat := 1087
def VR_CALLPC_unpack_sig_get_bits_3 : BitVec 64 := 0x20fc#64
def VR_CALL_unpack_sig_get_bits_4 : Nat := 1097
def VR_CALLPC_unpack_sig_get_bits_4 : BitVec 64 := 0x2124#64
def VR_CALL_unpack_sig_get_bits_5 : Nat := 1110
def VR_CALLPC_unpack_sig_get_bits_5 : BitVec 64 := 0x2158#64
def VR_CALL_unpack_sig_write_sig_node : Nat := 1115
def VR_CALLPC_unpack_sig_write_sig_node : BitVec 64 := 0x216c#64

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
theorem VR_PC_us_r_eq_images : VR_PC_us_r = Images.VR_PC_us_r := rfl
theorem VR_PC_us_put_eq_images : VR_PC_us_put = Images.VR_PC_us_put := rfl
theorem VR_PC_us_fail_eq_images : VR_PC_us_fail = Images.VR_PC_us_fail := rfl
theorem VR_PC_us_ret_eq_images : VR_PC_us_ret = Images.VR_PC_us_ret := rfl
theorem VR_PC_gamma_select_eq_images : VR_PC_gamma_select = Images.VR_PC_gamma_select := rfl
theorem VR_PC_gc_vgate_eq_images : VR_PC_gc_vgate = Images.VR_PC_gc_vgate := rfl
theorem VR_PC_gc_vf180_eq_images : VR_PC_gc_vf180 = Images.VR_PC_gc_vf180 := rfl

end ShrincsGolfCandidate.Bgs4.Machine.AutoLayout
