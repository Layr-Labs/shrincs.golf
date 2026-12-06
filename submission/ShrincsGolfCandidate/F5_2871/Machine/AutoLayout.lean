import ShrincsGolfCandidate.F5_2871.Machine.Images
import ShrincsGolfCandidate.F5_2871.Machine.Rv

namespace ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Images ShrincsGolfCandidate.F5_2871.Machine.Rv

abbrev DATA_BASE : BitVec 64 := 0xfffcb0#64
abbrev ADDR_HBUF : BitVec 64 := 0x1000#64
abbrev ADDR_HOUT : BitVec 64 := 0x1040#64
abbrev ADDR_DIG : BitVec 64 := 0x1060#64
abbrev ADDR_CLAIM : BitVec 64 := 0x1080#64
abbrev ADDR_SALT : BitVec 64 := 0x10a0#64
abbrev ADDR_CTRS : BitVec 64 := 0x10c0#64
abbrev ADDR_POS : BitVec 64 := 0x1100#64
abbrev ADDR_UINIT : BitVec 64 := 0x1108#64
abbrev ADDR_EDGES : BitVec 64 := 0x1110#64
abbrev ADDR_OWNERS : BitVec 64 := 0x1170#64
abbrev ADDR_DIGS : BitVec 64 := 0x1200#64
abbrev ADDR_WOTS_DIG : BitVec 64 := 0x1500#64
abbrev ADDR_WBUF : BitVec 64 := 0x1600#64
abbrev ADDR_MIDBUF : BitVec 64 := 0x1800#64
abbrev ADDR_TAIL : BitVec 64 := 0x1900#64
abbrev ADDR_AUTH0 : BitVec 64 := 0x1a00#64
abbrev ADDR_MSTACK : BitVec 64 := 0x1b00#64
abbrev ADDR_OSTACK : BitVec 64 := 0x1d00#64
abbrev ADDR_NARR : BitVec 64 := 0x2000#64
abbrev ADDR_ROW_A : BitVec 64 := 0x4000#64
abbrev ADDR_ROW_B : BitVec 64 := 0x6000#64
abbrev ADDR_TOP : BitVec 64 := 0x8000#64

/-! ### KG labels and function slices -/
abbrev KG_PC_start : BitVec 64 := 0x1000#64
abbrev KG_PC_kg_leaf_loop : BitVec 64 := 0x1008#64
abbrev KG_PC_kg_wbuf_zero : BitVec 64 := 0x1014#64
abbrev KG_PC_kg_wots_loop : BitVec 64 := 0x1038#64
abbrev KG_PC_kg_stack_loop : BitVec 64 := 0x1110#64
abbrev KG_PC_kg_stack_merge : BitVec 64 := 0x1134#64
abbrev KG_PC_kg_leaf_next : BitVec 64 := 0x1178#64
abbrev KG_PC_hout_nodem : BitVec 64 := 0x119c#64
abbrev KG_PC_hout_nodec : BitVec 64 := 0x11a4#64
abbrev KG_PC_hout_body : BitVec 64 := 0x11a8#64
abbrev KG_PC_hash_merge_m : BitVec 64 := 0x11dc#64
abbrev KG_PC_run_chain_c : BitVec 64 := 0x1228#64
abbrev KG_PC_run_chain_c_loop : BitVec 64 := 0x1244#64
abbrev KG_PC_run_chain_c_done : BitVec 64 := 0x1284#64
def KG_CODE_start : List (BitVec 32) := [
  0x00000413#32, 0x10000493#32, 0x000012b7#32, 0x60028293#32, 0x18028313#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32,
  0x00c41293#32, 0x31c2e293#32, 0x00001337#32, 0x60533023#32, 0x00000993#32, 0x00000913#32, 0x000012b7#32, 0x00c41313#32,
  0x30536313#32, 0x01891393#32, 0x00736333#32, 0x0062b023#32, 0x0002b423#32, 0x00003303#32, 0x00803383#32, 0x0062b823#32,
  0x0072bc23#32, 0x0202b023#32, 0x0202b423#32, 0x0202b823#32, 0x0202bc23#32, 0x00000293#32, 0x00001537#32, 0x04000593#32,
  0x04050613#32, 0x00000073#32, 0x11c000ef#32, 0x00c41693#32, 0x3186e693#32, 0x01891293#32, 0x0056e6b3#32, 0x00000713#32,
  0x02000793#32, 0x00000813#32, 0x04400893#32, 0x17c000ef#32, 0x00491293#32, 0x00001337#32, 0x00530333#32, 0x60a33423#32,
  0x00367393#32, 0x03e39393#32, 0x0075e3b3#32, 0x60733823#32, 0x00265393#32, 0x012393b3#32, 0x0079e9b3#32, 0x00190913#32,
  0x01400293#32, 0xf4596ae3#32, 0x00001537#32, 0x77353c23#32, 0x60050513#32, 0x00000293#32, 0x18000593#32, 0xa4050613#32,
  0x00000073#32, 0x00000b93#32, 0x00040c13#32, 0x090000ef#32, 0x005b9293#32, 0x00002337#32, 0x00530333#32, 0x001c7293#32,
  0x00029a63#32, 0xb0a33023#32, 0xb0b33423#32, 0xb0c33823#32, 0x0480006f#32, 0x00050793#32, 0x00058813#32, 0x00060893#32,
  0xb0033603#32, 0xb0833683#32, 0xb1033703#32, 0x001c5c13#32, 0x001b8b93#32, 0x00cb9513#32, 0x32056513#32, 0x010c1293#32,
  0x00556533#32, 0x00000593#32, 0x074000ef#32, 0x030000ef#32, 0x00800293#32, 0xf85beee3#32, 0x00140413#32, 0xe89466e3#32,
  0x02a03023#32, 0x03d61293#32, 0x0055e2b3#32, 0x02503423#32, 0x00100293#32, 0x00000513#32, 0x00000073#32
]
theorem codeAt_KG_start : CodeAt keygenImage 0x1000#64 KG_CODE_start := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 0).take 103 = KG_CODE_start := by decide +kernel
  exact h ▸ List.take_prefix 103 (keygenImage.code.drop 0)
def CODE_hout_nodem : List (BitVec 32) := [
  0x00300613#32, 0x0080006f#32
]
theorem codeAt_KG_hout_nodem : CodeAt keygenImage 0x119c#64 CODE_hout_nodem := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 103).take 2 = CODE_hout_nodem := by decide +kernel
  exact h ▸ List.take_prefix 2 (keygenImage.code.drop 103)
def CODE_hout_nodec : List (BitVec 32) := [
  0x00200613#32, 0x000012b7#32, 0x0482b583#32, 0x00c595b3#32, 0x00c5d5b3#32, 0x0402b503#32, 0x0502b303#32, 0x0582b383#32,
  0x00500613#32, 0x02c37333#32, 0x02c3f3b3#32, 0x00730333#32, 0x02c37633#32, 0x00008067#32
]
theorem codeAt_KG_hout_nodec : CodeAt keygenImage 0x11a4#64 CODE_hout_nodec := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 105).take 14 = CODE_hout_nodec := by decide +kernel
  exact h ▸ List.take_prefix 14 (keygenImage.code.drop 105)
def KG_CODE_hash_merge_m : List (BitVec 32) := [
  0x00001337#32, 0x03d71393#32, 0x0076e3b3#32, 0x03d89e13#32, 0x01c86e33#32, 0x00a33023#32, 0x00b33423#32, 0x00c33823#32,
  0x00733c23#32, 0x02f33023#32, 0x03c33423#32, 0x02033823#32, 0x02033c23#32, 0x00000293#32, 0x00030513#32, 0x04000593#32,
  0x04030613#32, 0x00000073#32, 0x00008067#32
]
theorem codeAt_KG_hash_merge_m : CodeAt keygenImage 0x11dc#64 KG_CODE_hash_merge_m := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 119).take 19 = KG_CODE_hash_merge_m := by decide +kernel
  exact h ▸ List.take_prefix 19 (keygenImage.code.drop 119)
def KG_CODE_run_chain_c : List (BitVec 32) := [
  0x04088e63#32, 0x00008f13#32, 0x00001fb7#32, 0x00efb423#32, 0x020fb023#32, 0x020fb423#32, 0x020fbc23#32, 0x00f81333#32,
  0x00d36333#32, 0x006fb023#32, 0x00afb823#32, 0x00bfbc23#32, 0x02cfb823#32, 0x00000293#32, 0x000f8513#32, 0x04000593#32,
  0x040f8613#32, 0x00000073#32, 0xf35ff0ef#32, 0x00180813#32, 0xfff88893#32, 0xfc0894e3#32, 0x000f0067#32, 0x00008067#32
]
theorem codeAt_KG_run_chain_c : CodeAt keygenImage 0x1228#64 KG_CODE_run_chain_c := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 138).take 24 = KG_CODE_run_chain_c := by decide +kernel
  exact h ▸ List.take_prefix 24 (keygenImage.code.drop 138)

/-! ### SG labels and function slices -/
abbrev SG_PC_start : BitVec 64 := 0x1000#64
abbrev SG_PC_sg_fts_loop : BitVec 64 := 0x1090#64
abbrev SG_PC_sg_fts_ok : BitVec 64 := 0x10c8#64
abbrev SG_PC_sg_fail : BitVec 64 := 0x1100#64
abbrev SG_PC_hout_nodem : BitVec 64 := 0x110c#64
abbrev SG_PC_hout_nodec : BitVec 64 := 0x1114#64
abbrev SG_PC_hout_body : BitVec 64 := 0x1118#64
abbrev SG_PC_hash_merge_m : BitVec 64 := 0x114c#64
abbrev SG_PC_hash_merge_c : BitVec 64 := 0x1164#64
abbrev SG_PC_run_chain_c : BitVec 64 := 0x11a0#64
abbrev SG_PC_run_chain_c_loop : BitVec 64 := 0x11bc#64
abbrev SG_PC_run_chain_c_done : BitVec 64 := 0x11fc#64
abbrev SG_PC_unrank_shape : BitVec 64 := 0x1200#64
abbrev SG_PC_unrank_k_loop : BitVec 64 := 0x1230#64
abbrev SG_PC_unrank_hi_ok : BitVec 64 := 0x1240#64
abbrev SG_PC_unrank_d_loop : BitVec 64 := 0x1248#64
abbrev SG_PC_unrank_pick_done : BitVec 64 := 0x1264#64
abbrev SG_PC_check_hmsg : BitVec 64 := 0x1284#64
abbrev SG_PC_check_hmsg_fail : BitVec 64 := 0x12c4#64
abbrev SG_PC_decode_hmsg : BitVec 64 := 0x12cc#64
abbrev SG_PC_dec_edges_loop : BitVec 64 := 0x1334#64
abbrev SG_PC_dec_gl_hi_loop : BitVec 64 := 0x13a4#64
abbrev SG_PC_dec_gl_mid_loop : BitVec 64 := 0x13d8#64
abbrev SG_PC_dec_gl_lo_loop : BitVec 64 := 0x1428#64
abbrev SG_PC_wots_eval_digest : BitVec 64 := 0x14a8#64
abbrev SG_PC_wed_extract : BitVec 64 := 0x152c#64
abbrev SG_PC_wed_lo_loop : BitVec 64 := 0x1548#64
abbrev SG_PC_wed_hi_loop : BitVec 64 := 0x1568#64
abbrev SG_PC_wed_fail : BitVec 64 := 0x15a4#64
abbrev SG_PC_muladd_u32 : BitVec 64 := 0x15b0#64
abbrev SG_PC_muladd_loop : BitVec 64 := 0x15c4#64
abbrev SG_PC_bit_put : BitVec 64 := 0x15ec#64
abbrev SG_PC_store_le_bytes : BitVec 64 := 0x1644#64
abbrev SG_PC_store_le_loop : BitVec 64 := 0x1648#64
abbrev SG_PC_pack_sig : BitVec 64 := 0x1660#64
abbrev SG_PC_ps_mid_zero : BitVec 64 := 0x1690#64
abbrev SG_PC_ps_chain_loop : BitVec 64 := 0x16b0#64
abbrev SG_PC_ps_merkle_loop : BitVec 64 := 0x16fc#64
abbrev SG_PC_ps_chk15 : BitVec 64 := 0x1710#64
abbrev SG_PC_ps_chk25 : BitVec 64 := 0x1720#64
abbrev SG_PC_ps_chk34 : BitVec 64 := 0x1730#64
abbrev SG_PC_ps_m_uncarried : BitVec 64 := 0x1740#64
abbrev SG_PC_ps_m_carried : BitVec 64 := 0x177c#64
abbrev SG_PC_ps_m_next : BitVec 64 := 0x17e0#64
abbrev SG_PC_ps_mid_copy : BitVec 64 := 0x1804#64
abbrev SG_PC_ps_tail_zero : BitVec 64 := 0x18f4#64
abbrev SG_PC_ps_q10_pack : BitVec 64 := 0x1918#64
abbrev SG_PC_ps_q13_grp : BitVec 64 := 0x193c#64
abbrev SG_PC_ps_q13_pack : BitVec 64 := 0x195c#64
abbrev SG_PC_ps_tail_store : BitVec 64 := 0x199c#64
abbrev SG_PC_bgs_build_owner : BitVec 64 := 0x19e0#64
abbrev SG_PC_bo_chk5 : BitVec 64 := 0x1a50#64
abbrev SG_PC_bo_chk11 : BitVec 64 := 0x1a68#64
abbrev SG_PC_bo_gl : BitVec 64 := 0x1a84#64
abbrev SG_PC_bo_meta_done : BitVec 64 := 0x1a94#64
abbrev SG_PC_bo_lf_loop : BitVec 64 := 0x1ac4#64
abbrev SG_PC_bo_guard_full : BitVec 64 := 0x1c08#64
abbrev SG_PC_bo_no_guard : BitVec 64 := 0x1c14#64
abbrev SG_PC_bo_guard_done : BitVec 64 := 0x1c20#64
abbrev SG_PC_bo_child_zero : BitVec 64 := 0x1c58#64
abbrev SG_PC_bo_leaf_hash : BitVec 64 := 0x1c64#64
abbrev SG_PC_bo_stack_loop : BitVec 64 := 0x1c98#64
abbrev SG_PC_bo_edge_full : BitVec 64 := 0x1da4#64
abbrev SG_PC_bo_edge_done : BitVec 64 := 0x1dac#64
abbrev SG_PC_bo_stack_merge : BitVec 64 := 0x1de4#64
abbrev SG_PC_bo_lf_next : BitVec 64 := 0x1e58#64
abbrev SG_PC_bgs_sign : BitVec 64 := 0x1eac#64
abbrev SG_PC_bs_round_loop : BitVec 64 := 0x1edc#64
abbrev SG_PC_bs_not_r0 : BitVec 64 := 0x1ee8#64
abbrev SG_PC_bs_ow_loop : BitVec 64 := 0x1f00#64
abbrev SG_PC_bs_top5_loop : BitVec 64 := 0x1f94#64
abbrev SG_PC_bs_top_lvl : BitVec 64 := 0x1ff0#64
abbrev SG_PC_bs_top_pair : BitVec 64 := 0x2038#64
abbrev SG_PC_bs_top_done : BitVec 64 := 0x20b0#64
abbrev SG_PC_wots_leaf_sign : BitVec 64 := 0x2108#64
abbrev SG_PC_wl_wbuf_zero : BitVec 64 := 0x2178#64
abbrev SG_PC_wl_loop : BitVec 64 := 0x21b0#64
abbrev SG_PC_wl_no_tap : BitVec 64 := 0x229c#64
abbrev SG_PC_wl_store_end : BitVec 64 := 0x22b4#64
abbrev SG_PC_ht_sign : BitVec 64 := 0x234c#64
abbrev SG_PC_hs_layer_loop : BitVec 64 := 0x2388#64
abbrev SG_PC_hs_grind_loop : BitVec 64 := 0x2454#64
abbrev SG_PC_hs_grind_ok : BitVec 64 := 0x24a0#64
abbrev SG_PC_hs_tree_loop : BitVec 64 := 0x24bc#64
abbrev SG_PC_hs_compute_leaf : BitVec 64 := 0x24dc#64
abbrev SG_PC_hs_have_leaf : BitVec 64 := 0x2500#64
abbrev SG_PC_hs_stack_loop : BitVec 64 := 0x2508#64
abbrev SG_PC_hs_auth_store : BitVec 64 := 0x253c#64
abbrev SG_PC_hs_no_auth_tap : BitVec 64 := 0x2548#64
abbrev SG_PC_hs_stack_merge : BitVec 64 := 0x2570#64
abbrev SG_PC_hs_root_ready : BitVec 64 := 0x25d8#64
abbrev SG_PC_hs_tree_next : BitVec 64 := 0x2608#64
abbrev SG_PC_hs_exit : BitVec 64 := 0x2620#64
def SG_CODE_start : List (BitVec 32) := [
  0x65c010ef#32, 0x00200313#32, 0x0062b023#32, 0x0002b423#32, 0x01003303#32, 0x01803383#32, 0x0062b823#32, 0x0072bc23#32,
  0x03003303#32, 0x0262b023#32, 0x03803303#32, 0x0262b423#32, 0x04003303#32, 0x0262b823#32, 0x04803303#32, 0x0262bc23#32,
  0x00000293#32, 0x00001537#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0x000012b7#32, 0x04028293#32,
  0x0002b403#32, 0x0082b483#32, 0x0102b903#32, 0x00197913#32, 0x000012b7#32, 0x00891313#32, 0x00336313#32, 0x0062b023#32,
  0x0002b423#32, 0x0092bc23#32, 0x00000993#32, 0x02000a37#32, 0x01344333#32, 0x000012b7#32, 0x0062b823#32, 0x00000293#32,
  0x00001537#32, 0x04000593#32, 0x00001637#32, 0x06060613#32, 0x00000073#32, 0x1d0000ef#32, 0x00051863#32, 0x00198993#32,
  0xfd49e8e3#32, 0x03c0006f#32, 0x01344333#32, 0x000012b7#32, 0x0a028293#32, 0x0062b023#32, 0x0092b423#32, 0x0122b823#32,
  0x1ec000ef#32, 0x5c9000ef#32, 0x264010ef#32, 0x00051a63#32, 0x570000ef#32, 0x00100293#32, 0x00000513#32, 0x00000073#32,
  0x00100293#32, 0x00100513#32, 0x00000073#32
]
theorem codeAt_SG_start : CodeAt signImage 0x1000#64 SG_CODE_start := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 0).take 67 = SG_CODE_start := by decide +kernel
  exact h ▸ List.take_prefix 67 (signImage.code.drop 0)
theorem codeAt_SG_hout_nodem : CodeAt signImage 0x110c#64 CODE_hout_nodem := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 67).take 2 = CODE_hout_nodem := by decide +kernel
  exact h ▸ List.take_prefix 2 (signImage.code.drop 67)
theorem codeAt_SG_hout_nodec : CodeAt signImage 0x1114#64 CODE_hout_nodec := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 69).take 14 = CODE_hout_nodec := by decide +kernel
  exact h ▸ List.take_prefix 14 (signImage.code.drop 69)
def SG_CODE_hash_merge_m : List (BitVec 32) := [
  0x03d71393#32, 0x0076e6b3#32, 0x03d89393#32, 0x00786833#32, 0x00000713#32, 0x00000893#32
]
theorem codeAt_SG_hash_merge_m : CodeAt signImage 0x114c#64 SG_CODE_hash_merge_m := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 83).take 6 = SG_CODE_hash_merge_m := by decide +kernel
  exact h ▸ List.take_prefix 6 (signImage.code.drop 83)
def CODE_hash_merge_c : List (BitVec 32) := [
  0x00001337#32, 0x00a33023#32, 0x00b33423#32, 0x00c33823#32, 0x00d33c23#32, 0x02f33023#32, 0x03033423#32, 0x02e33823#32,
  0x03133c23#32, 0x00000293#32, 0x00030513#32, 0x04000593#32, 0x04030613#32, 0x00000073#32, 0x00008067#32
]
theorem codeAt_SG_hash_merge_c : CodeAt signImage 0x1164#64 CODE_hash_merge_c := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 89).take 15 = CODE_hash_merge_c := by decide +kernel
  exact h ▸ List.take_prefix 15 (signImage.code.drop 89)
def SG_CODE_run_chain_c : List (BitVec 32) := [
  0x04088e63#32, 0x00008f13#32, 0x00001fb7#32, 0x00efb423#32, 0x020fb023#32, 0x020fb423#32, 0x020fbc23#32, 0x00f81333#32,
  0x00d36333#32, 0x006fb023#32, 0x00afb823#32, 0x00bfbc23#32, 0x02cfb823#32, 0x00000293#32, 0x000f8513#32, 0x04000593#32,
  0x040f8613#32, 0x00000073#32, 0xf2dff0ef#32, 0x00180813#32, 0xfff88893#32, 0xfc0894e3#32, 0x000f0067#32, 0x00008067#32
]
theorem codeAt_SG_run_chain_c : CodeAt signImage 0x11a0#64 SG_CODE_run_chain_c := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 104).take 24 = SG_CODE_run_chain_c := by decide +kernel
  exact h ▸ List.take_prefix 24 (signImage.code.drop 104)
def CODE_unrank_shape : List (BitVec 32) := [
  0x010002b7#32, 0xed028293#32, 0x00351313#32, 0x006282b3#32, 0x0052c683#32, 0x0062c703#32, 0x0072c303#32, 0x00431313#32,
  0x010007b7#32, 0xef078793#32, 0x006787b3#32, 0x00000813#32, 0x01028333#32, 0x00034383#32, 0x00e3e463#32, 0x00070393#32,
  0x00000e13#32, 0x02038063#32, 0x41c70eb3#32, 0x01d78eb3#32, 0x000ecf03#32, 0x01e5e863#32, 0x41e585b3#32, 0x001e0e13#32,
  0xfe7e64e3#32, 0x00381e93#32, 0x01d60eb3#32, 0x01ceb023#32, 0x41c70733#32, 0x01078793#32, 0x00180813#32, 0xfad86ae3#32,
  0x00008067#32
]
theorem codeAt_SG_unrank_shape : CodeAt signImage 0x1200#64 CODE_unrank_shape := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 128).take 33 = CODE_unrank_shape := by decide +kernel
  exact h ▸ List.take_prefix 33 (signImage.code.drop 128)
def CODE_check_hmsg : List (BitVec 32) := [
  0x000012b7#32, 0x06028293#32, 0x01000337#32, 0xeb030313#32, 0x0002b383#32, 0x0253d393#32, 0x56e00e13#32, 0x03c3f263#32,
  0x0102b383#32, 0x00033e03#32, 0x01c3fc63#32, 0x0182b383#32, 0x01033e03#32, 0x01c3f663#32, 0x00100513#32, 0x00008067#32,
  0x00000513#32, 0x00008067#32
]
theorem codeAt_SG_check_hmsg : CodeAt signImage 0x1284#64 CODE_check_hmsg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 161).take 18 = CODE_check_hmsg := by decide +kernel
  exact h ▸ List.take_prefix 18 (signImage.code.drop 161)
def CODE_decode_hmsg : List (BitVec 32) := [
  0xfc010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x000012b7#32,
  0x06028293#32, 0x0002b303#32, 0x01b31313#32, 0x01b35313#32, 0x000013b7#32, 0x10038393#32, 0x0063b023#32, 0x0082b303#32,
  0x02f35e13#32, 0x03fe7e13#32, 0x01c3b423#32, 0x00001eb7#32, 0x110e8e93#32, 0x00001f37#32, 0x170f0f13#32, 0x01cf3023#32,
  0x00000f93#32, 0x00b00513#32, 0x00f37593#32, 0x003f9613#32, 0x00ce86b3#32, 0x00b6b023#32, 0x00fe7e13#32, 0x004e1e13#32,
  0x00be6e33#32, 0x00cf06b3#32, 0x01c6b423#32, 0x00435313#32, 0x001f8f93#32, 0xfcafeae3#32, 0x00737593#32, 0x04bebc23#32,
  0x01000337#32, 0xeb030313#32, 0x0102b403#32, 0x00833383#32, 0x02747433#32, 0x10600393#32, 0x027475b3#32, 0x02745433#32,
  0x00000513#32, 0x00001637#32, 0x20060613#32, 0xe69ff0ef#32, 0x00100493#32, 0x00500913#32, 0x09700393#32, 0x027475b3#32,
  0x02745433#32, 0x00100513#32, 0x00649613#32, 0x00001e37#32, 0x200e0e13#32, 0x01c60633#32, 0xe3dff0ef#32, 0x00148493#32,
  0xfd24ece3#32, 0x00600493#32, 0x00800913#32, 0x09700393#32, 0x027475b3#32, 0x02745433#32, 0x00100513#32, 0x00649613#32,
  0x00001e37#32, 0x200e0e13#32, 0x01c60633#32, 0xe09ff0ef#32, 0x00148493#32, 0xfd24ece3#32, 0x000012b7#32, 0x06028293#32,
  0x01000337#32, 0xeb030313#32, 0x0182b403#32, 0x01833383#32, 0x02747433#32, 0x00800493#32, 0x00b00913#32, 0x09700393#32,
  0x027475b3#32, 0x02745433#32, 0x00100513#32, 0x00649613#32, 0x00001e37#32, 0x200e0e13#32, 0x01c60633#32, 0xdb9ff0ef#32,
  0x00148493#32, 0xfd24ece3#32, 0x3eb00393#32, 0x027475b3#32, 0x02745433#32, 0x00200513#32, 0x00001637#32, 0x34060613#32,
  0xd95ff0ef#32, 0x1af00393#32, 0x027475b3#32, 0x00300513#32, 0x00001637#32, 0x4c060613#32, 0xd7dff0ef#32, 0x00013083#32,
  0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x04010113#32, 0x00008067#32
]
theorem codeAt_SG_decode_hmsg : CodeAt signImage 0x12cc#64 CODE_decode_hmsg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 179).take 119 = CODE_decode_hmsg := by decide +kernel
  exact h ▸ List.take_prefix 119 (signImage.code.drop 179)
def CODE_wots_eval_digest : List (BitVec 32) := [
  0x000012b7#32, 0x04028293#32, 0x0002be03#32, 0x0082be83#32, 0x003e9e93#32, 0x003ede93#32, 0x0102b303#32, 0x0182b383#32,
  0x00500f13#32, 0x03e37333#32, 0x03e3f3b3#32, 0x00730333#32, 0x03e37333#32, 0x03d31313#32, 0x006eeeb3#32, 0x010002b7#32,
  0xcb028293#32, 0x00751313#32, 0x006282b3#32, 0x0302b303#32, 0x026e5f33#32, 0x026e7e33#32, 0x0402b383#32, 0x0a7f7063#32,
  0x0382b303#32, 0x026edfb3#32, 0x026efeb3#32, 0x0482b683#32, 0x08dff663#32, 0x03f38733#32, 0x01e70733#32, 0x00058463#32,
  0x06c71e63#32, 0x0182b783#32, 0x0202b803#32, 0x0282b883#32, 0x00001f37#32, 0x500f0f13#32, 0x00000f93#32, 0x00000693#32,
  0x02fe7333#32, 0x02fe5e33#32, 0x006f3023#32, 0x006f8fb3#32, 0x008f0f13#32, 0x00168693#32, 0xff06e4e3#32, 0x00000693#32,
  0x02fef333#32, 0x02fedeb3#32, 0x006f3023#32, 0x006f8fb3#32, 0x008f0f13#32, 0x00168693#32, 0xff16e4e3#32, 0x0502b303#32,
  0x01f36e63#32, 0x41f303b3#32, 0x00f3fa63#32, 0x007f3023#32, 0x00100513#32, 0x00070593#32, 0x00008067#32, 0x00000513#32,
  0x00000593#32, 0x00008067#32
]
theorem codeAt_SG_wots_eval_digest : CodeAt signImage 0x14a8#64 CODE_wots_eval_digest := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 298).take 66 = CODE_wots_eval_digest := by decide +kernel
  exact h ▸ List.take_prefix 66 (signImage.code.drop 298)
def SG_CODE_muladd_u32 : List (BitVec 32) := [
  0x000022b7#32, 0x90028293#32, 0x00002337#32, 0x9a030313#32, 0x00058393#32, 0x0002be03#32, 0x02ae0eb3#32, 0x007e8eb3#32,
  0x020e9f13#32, 0x020f5f13#32, 0x020ed393#32, 0x01e2b023#32, 0x00828293#32, 0xfe62e0e3#32, 0x00008067#32
]
theorem codeAt_SG_muladd_u32 : CodeAt signImage 0x15b0#64 SG_CODE_muladd_u32 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 364).take 15 = SG_CODE_muladd_u32 := by decide +kernel
  exact h ▸ List.take_prefix 15 (signImage.code.drop 364)
def SG_CODE_bit_put : List (BitVec 32) := [
  0x00355293#32, 0x00757313#32, 0x000023b7#32, 0x80038393#32, 0x005383b3#32, 0x00659e33#32, 0x0003ce83#32, 0x01ceeeb3#32,
  0x01d38023#32, 0x008e5e13#32, 0x0013ce83#32, 0x01ceeeb3#32, 0x01d380a3#32, 0x008e5e13#32, 0x0023ce83#32, 0x01ceeeb3#32,
  0x01d38123#32, 0x008e5e13#32, 0x0033ce83#32, 0x01ceeeb3#32, 0x01d381a3#32, 0x00008067#32
]
theorem codeAt_SG_bit_put : CodeAt signImage 0x15ec#64 SG_CODE_bit_put := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 379).take 22 = SG_CODE_bit_put := by decide +kernel
  exact h ▸ List.take_prefix 22 (signImage.code.drop 379)
def SG_CODE_store_le_bytes : List (BitVec 32) := [
  0x00000293#32, 0x00550333#32, 0x00b30023#32, 0x0085d593#32, 0x00128293#32, 0xfec2e8e3#32, 0x00008067#32
]
theorem codeAt_SG_store_le_bytes : CodeAt signImage 0x1644#64 SG_CODE_store_le_bytes := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 401).take 7 = SG_CODE_store_le_bytes := by decide +kernel
  exact h ▸ List.take_prefix 7 (signImage.code.drop 401)
def SG_CODE_pack_sig : List (BitVec 32) := [
  0xfc010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x000022b7#32, 0x80028293#32, 0x00002337#32, 0x8c030313#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x05000413#32,
  0x000024b7#32, 0x00000913#32, 0x08800993#32, 0x00000a13#32, 0x00040513#32, 0x0004b583#32, 0x00800613#32, 0xf89ff0ef#32,
  0x00840513#32, 0x0084ba83#32, 0x000a8593#32, 0x00700613#32, 0xf75ff0ef#32, 0x000a0513#32, 0x038ad593#32, 0xf11ff0ef#32,
  0x00f40413#32, 0x02048493#32, 0x006a0a13#32, 0x00190913#32, 0xfd3960e3#32, 0x00000913#32, 0x02a00993#32, 0x00000a93#32,
  0x00500293#32, 0x00591663#32, 0x00d00a93#32, 0x0700006f#32, 0x00f00293#32, 0x00591663#32, 0x00e00a93#32, 0x0600006f#32,
  0x01900293#32, 0x00591663#32, 0x00d00a93#32, 0x0500006f#32, 0x02200293#32, 0x00591663#32, 0x00b00a93#32, 0x0400006f#32,
  0x00040513#32, 0x0004b583#32, 0x00800613#32, 0xef9ff0ef#32, 0x00840513#32, 0x0084ba83#32, 0x000a8593#32, 0x00600613#32,
  0xee5ff0ef#32, 0x000a0513#32, 0x030ad593#32, 0xe81ff0ef#32, 0x00e40413#32, 0x00da0a13#32, 0x0680006f#32, 0x0004b303#32,
  0x0084b383#32, 0x04000e13#32, 0x415e0e33#32, 0x01535eb3#32, 0x01c39f33#32, 0x01eeeeb3#32, 0x0153dfb3#32, 0x03f13c23#32,
  0x00040513#32, 0x000e8593#32, 0x00800613#32, 0xe99ff0ef#32, 0x00840513#32, 0x03813583#32, 0x00400613#32, 0xe89ff0ef#32,
  0x000a0513#32, 0x03813583#32, 0x0205d593#32, 0xe21ff0ef#32, 0x00c40413#32, 0x01d00293#32, 0x415282b3#32, 0x005a0a33#32,
  0x02048493#32, 0x00190913#32, 0xf1396ae3#32, 0x000022b7#32, 0x80028293#32, 0x00001337#32, 0xa8c30313#32, 0x00000393#32,
  0x0ab00e13#32, 0x00728eb3#32, 0x000ecf03#32, 0x00730eb3#32, 0x01ee8023#32, 0x00138393#32, 0xffc3e6e3#32, 0x0ab2c283#32,
  0x00001337#32, 0x0a030313#32, 0x00033383#32, 0x00833e03#32, 0x01033e83#32, 0x00001337#32, 0x0c030313#32, 0x00033503#32,
  0x00833583#32, 0x01033603#32, 0x01833683#32, 0x01465a13#32, 0x02c61613#32, 0x02c65613#32, 0x00739f13#32, 0x005f6f33#32,
  0x0393df93#32, 0x007e1713#32, 0x00efefb3#32, 0x039e5713#32, 0x007e9793#32, 0x00f76733#32, 0x00851793#32, 0x00f76733#32,
  0x01f59793#32, 0x00f76733#32, 0x03761793#32, 0x00f76733#32, 0x00965793#32, 0x00b69813#32, 0x0107e7b3#32, 0x000022b7#32,
  0x90028293#32, 0x020f1313#32, 0x02035313#32, 0x0062b023#32, 0x020f5313#32, 0x0062b423#32, 0x020f9313#32, 0x02035313#32,
  0x0062b823#32, 0x020fd313#32, 0x0062bc23#32, 0x02071313#32, 0x02035313#32, 0x0262b023#32, 0x02075313#32, 0x0262b423#32,
  0x02f2b823#32, 0x00002337#32, 0x93830313#32, 0x000023b7#32, 0x9a038393#32, 0x00033023#32, 0x00830313#32, 0xfe736ce3#32,
  0x000a0593#32, 0x000032b7#32, 0x62028293#32, 0x00003337#32, 0x52030313#32, 0x00500393#32, 0x027585b3#32, 0x0102be03#32,
  0x01c585b3#32, 0xfe028293#32, 0xfe62f8e3#32, 0x00950537#32, 0x2f950513#32, 0xc7dff0ef#32, 0x00c00413#32, 0x00d00293#32,
  0x02540333#32, 0x00531393#32, 0x00002e37#32, 0x007e0333#32, 0x18030293#32, 0x00000593#32, 0x00500393#32, 0x027585b3#32,
  0x0102be03#32, 0x01c585b3#32, 0xfe028293#32, 0xfe62f8e3#32, 0x48c27537#32, 0x39550513#32, 0xc39ff0ef#32, 0xfff40413#32,
  0xfa045ee3#32, 0x00001437#32, 0xb3740413#32, 0x000024b7#32, 0x90048493#32, 0x00000913#32, 0x01400993#32, 0x00040513#32,
  0x0004b583#32, 0x00400613#32, 0xc9dff0ef#32, 0x00440413#32, 0x00848493#32, 0x00190913#32, 0xff3962e3#32, 0x00013083#32,
  0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x04010113#32, 0x00008067#32
]
theorem codeAt_SG_pack_sig : CodeAt signImage 0x1660#64 SG_CODE_pack_sig := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 408).take 224 = SG_CODE_pack_sig := by decide +kernel
  exact h ▸ List.take_prefix 224 (signImage.code.drop 408)
def SG_CODE_bgs_build_owner : List (BitVec 32) := [
  0xf7010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32, 0x05a13c23#32, 0x07b13023#32, 0x00050413#32, 0x00058493#32,
  0x00060913#32, 0x00068993#32, 0x000012b7#32, 0x10028293#32, 0x0002ba03#32, 0x00400a93#32, 0x00100b13#32, 0x00000293#32,
  0x00041863#32, 0x00000b13#32, 0x00000313#32, 0x0480006f#32, 0x00500393#32, 0x00741a63#32, 0x00200b13#32, 0x00100293#32,
  0x01500313#32, 0x0300006f#32, 0x00b00393#32, 0x00741c63#32, 0x00300a93#32, 0x00300b13#32, 0x00100293#32, 0x02e00313#32,
  0x0140006f#32, 0x00241313#32, 0x00500393#32, 0x00746463#32, 0x00130313#32, 0x06513423#32, 0x06613823#32, 0x00341393#32,
  0x00001e37#32, 0x110e0e13#32, 0x007e0e33#32, 0x000e3e03#32, 0x07c13c23#32, 0x00100393#32, 0x015393b3#32, 0x08713023#32,
  0x00000b93#32, 0x06813283#32, 0x14028663#32, 0x000012b7#32, 0x00841313#32, 0x00136313#32, 0x00c49393#32, 0x00736333#32,
  0x014b9393#32, 0x00736333#32, 0x0062b023#32, 0x0142b423#32, 0x00003303#32, 0x00803383#32, 0x0062b823#32, 0x0072bc23#32,
  0x0202b023#32, 0x0202b423#32, 0x0202b823#32, 0x0202bc23#32, 0x00000293#32, 0x00001537#32, 0x04000593#32, 0x00001637#32,
  0x04060613#32, 0x00000073#32, 0xdecff0ef#32, 0x010002b7#32, 0xed028293#32, 0x003b1313#32, 0x006282b3#32, 0x015282b3#32,
  0x0002c383#32, 0x00841693#32, 0x0046e693#32, 0x00c49293#32, 0x0056e6b3#32, 0x014b9293#32, 0x0056e6b3#32, 0x000a0713#32,
  0x01800793#32, 0x00000813#32, 0x0a098063#32, 0x07813283#32, 0x085b9c63#32, 0x00641293#32, 0x003a9313#32, 0x006282b3#32,
  0x00001337#32, 0x20030313#32, 0x006282b3#32, 0x0002be03#32, 0x41c388b3#32, 0x08d13423#32, 0xe08ff0ef#32, 0x07013283#32,
  0xfff28293#32, 0x00529293#32, 0x00002337#32, 0x00530333#32, 0x00a33023#32, 0x00b33423#32, 0x00c33823#32, 0x010002b7#32,
  0xed028293#32, 0x003b1313#32, 0x006282b3#32, 0x015282b3#32, 0x0002c383#32, 0x00641293#32, 0x003a9313#32, 0x006282b3#32,
  0x00001337#32, 0x20030313#32, 0x006282b3#32, 0x0002b883#32, 0x41138833#32, 0x08813683#32, 0x000a0713#32, 0x01800793#32,
  0xda0ff0ef#32, 0x01c0006f#32, 0x00038893#32, 0xd94ff0ef#32, 0x0100006f#32, 0x00000513#32, 0x00000593#32, 0x00000613#32,
  0x00060713#32, 0x00058693#32, 0x00050613#32, 0x00b00293#32, 0x02540463#32, 0x00f4f293#32, 0x00429293#32, 0x017282b3#32,
  0x00529293#32, 0x005902b3#32, 0x0002b783#32, 0x0082b803#32, 0x0102b883#32, 0x0100006f#32, 0x00000793#32, 0x00000813#32,
  0x00000893#32, 0x00841513#32, 0x00856513#32, 0x00c49293#32, 0x00556533#32, 0x014b9293#32, 0x00556533#32, 0x000a0593#32,
  0xce4ff0ef#32, 0xc90ff0ef#32, 0x00050c13#32, 0x00058c93#32, 0x00060d13#32, 0x00000d93#32, 0xfffa8f13#32, 0x41bf0f33#32,
  0x01bbdfb3#32, 0x010002b7#32, 0xed028293#32, 0x003b1313#32, 0x006282b3#32, 0x01e282b3#32, 0x0002c383#32, 0x00841693#32,
  0x00c6e693#32, 0x00c49293#32, 0x0056e6b3#32, 0x014f1293#32, 0x0056e6b3#32, 0x017f9293#32, 0x0056e6b3#32, 0x000c0513#32,
  0x000c8593#32, 0x000d0613#32, 0x000a0713#32, 0x01c00793#32, 0x00000813#32, 0x0a098863#32, 0x07813283#32, 0x01b2d2b3#32,
  0x0012c293#32, 0x0a5f9063#32, 0x00641293#32, 0x003f1313#32, 0x006282b3#32, 0x00001337#32, 0x20030313#32, 0x006282b3#32,
  0x0002be03#32, 0x41c388b3#32, 0x08d13423#32, 0xc74ff0ef#32, 0xfffa8f13#32, 0x41bf0f33#32, 0x07013283#32, 0x01e282b3#32,
  0x00529293#32, 0x00002337#32, 0x00530333#32, 0x00a33023#32, 0x00b33423#32, 0x00c33823#32, 0x010002b7#32, 0xed028293#32,
  0x003b1313#32, 0x006282b3#32, 0x01e282b3#32, 0x0002c383#32, 0x00641293#32, 0x003f1313#32, 0x006282b3#32, 0x00001337#32,
  0x20030313#32, 0x006282b3#32, 0x0002b883#32, 0x41138833#32, 0x08813683#32, 0x000a0713#32, 0x01c00793#32, 0xc04ff0ef#32,
  0x00c0006f#32, 0x00038893#32, 0xbf8ff0ef#32, 0x00050c13#32, 0x00058c93#32, 0x00060d13#32, 0x01bbdfb3#32, 0x001ff293#32,
  0x02029263#32, 0x005d9293#32, 0x00002337#32, 0xd0030313#32, 0x00530333#32, 0x01833023#32, 0x01933423#32, 0x01a33823#32,
  0x0780006f#32, 0x005d9293#32, 0x00002337#32, 0xd0030313#32, 0x00530333#32, 0x00033603#32, 0x00833683#32, 0x01033703#32,
  0x000c0793#32, 0x000c8813#32, 0x000d0893#32, 0xfffa8f13#32, 0x41bf0f33#32, 0x001fdf93#32, 0x00841513#32, 0x01056513#32,
  0x00c49293#32, 0x00556533#32, 0x014f1293#32, 0x00556533#32, 0x017f9293#32, 0x00556533#32, 0x000a0593#32, 0xb28ff0ef#32,
  0xad4ff0ef#32, 0x00050c13#32, 0x00058c93#32, 0x00060d13#32, 0x001d8d93#32, 0xe55de2e3#32, 0x001b8b93#32, 0x08013283#32,
  0xc65be2e3#32, 0x000c0513#32, 0x000c8593#32, 0x000d0613#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32,
  0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32, 0x05813d03#32,
  0x06013d83#32, 0x09010113#32, 0x00008067#32
]
theorem codeAt_SG_bgs_build_owner : CodeAt signImage 0x19e0#64 SG_CODE_bgs_build_owner := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 632).take 307 = SG_CODE_bgs_build_owner := by decide +kernel
  exact h ▸ List.take_prefix 307 (signImage.code.drop 632)
def SG_CODE_bgs_sign : List (BitVec 32) := [
  0xfb010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x00b00413#32, 0x000044b7#32, 0x00006937#32, 0x10000a13#32, 0x00041463#32, 0x04000a13#32, 0x00341293#32,
  0x00001337#32, 0x17030313#32, 0x00530333#32, 0x00033a83#32, 0x00000993#32, 0x00040513#32, 0x00098593#32, 0x00090613#32,
  0x415986b3#32, 0x0016b693#32, 0xacdff0ef#32, 0x00599293#32, 0x005482b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32,
  0x00198993#32, 0xfd49e8e3#32, 0x00048293#32, 0x00090493#32, 0x00028913#32, 0xfff40413#32, 0xf8045ce3#32, 0x000012b7#32,
  0x10028293#32, 0x0002bb03#32, 0x000012b7#32, 0x10828293#32, 0x0002ba83#32, 0x001ac293#32, 0x00529293#32, 0x005902b3#32,
  0x00003337#32, 0x0e030313#32, 0x0002b383#32, 0x00733023#32, 0x0082b383#32, 0x00733423#32, 0x0102b383#32, 0x00733823#32,
  0x00000993#32, 0x02000a13#32, 0x00699293#32, 0x005902b3#32, 0x0002b603#32, 0x0082b683#32, 0x0102b703#32, 0x0202b783#32,
  0x0282b803#32, 0x0302b883#32, 0x00c99513#32, 0x51456513#32, 0x000b0593#32, 0x9a4ff0ef#32, 0x948ff0ef#32, 0x00599293#32,
  0x00008337#32, 0x00530333#32, 0x00a33023#32, 0x00b33423#32, 0x00c33823#32, 0x00198993#32, 0xfb49e8e3#32, 0x00000413#32,
  0x02000a13#32, 0x00140293#32, 0x005ad333#32, 0x00134313#32, 0x00531313#32, 0x000083b7#32, 0x00638333#32, 0x08840393#32,
  0x00539393#32, 0x00002e37#32, 0x007e03b3#32, 0x00033e03#32, 0x01c3b023#32, 0x00833e03#32, 0x01c3b423#32, 0x01033e03#32,
  0x01c3b823#32, 0x001a5a13#32, 0x00000993#32, 0x00699293#32, 0x00008337#32, 0x005302b3#32, 0x0002b603#32, 0x0082b683#32,
  0x0102b703#32, 0x0202b783#32, 0x0282b803#32, 0x0302b883#32, 0x00400293#32, 0x408282b3#32, 0x00829513#32, 0x01456513#32,
  0x00c99313#32, 0x00656533#32, 0x000b0593#32, 0x8d4ff0ef#32, 0x00400293#32, 0x02540863#32, 0x888ff0ef#32, 0x00599293#32,
  0x00008337#32, 0x00530333#32, 0x00a33023#32, 0x00b33423#32, 0x00c33823#32, 0x00198993#32, 0xf949eae3#32, 0x00140413#32,
  0xf45ff06f#32, 0x000012b7#32, 0x04028293#32, 0x00001337#32, 0x08030313#32, 0x0002b383#32, 0x00733023#32, 0x0082b383#32,
  0x00733423#32, 0x0102b383#32, 0x00733823#32, 0x0182b383#32, 0x00733c23#32, 0x00013083#32, 0x00813403#32, 0x01013483#32,
  0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x05010113#32, 0x00008067#32
]
theorem codeAt_SG_bgs_sign : CodeAt signImage 0x1eac#64 SG_CODE_bgs_sign := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 939).take 151 = SG_CODE_bgs_sign := by decide +kernel
  exact h ▸ List.take_prefix 151 (signImage.code.drop 939)
def SG_CODE_wots_leaf_sign : List (BitVec 32) := [
  0xf9010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32, 0x00050413#32, 0x00058493#32, 0x00060913#32, 0x00068993#32,
  0x010002b7#32, 0xcb028293#32, 0x00741313#32, 0x006282b3#32, 0x0102ba03#32, 0x0182ba83#32, 0xfffa8a93#32, 0x0702bb03#32,
  0x000012b7#32, 0x60028293#32, 0x00001337#32, 0x78030313#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x00841293#32,
  0x01c2e293#32, 0x00c49313#32, 0x0062e2b3#32, 0x01891313#32, 0x0062e2b3#32, 0x00001337#32, 0x60030313#32, 0x00533023#32,
  0x00000c13#32, 0x00000b93#32, 0x000012b7#32, 0x00841313#32, 0x00536313#32, 0x00c49393#32, 0x00736333#32, 0x018b9393#32,
  0x00736333#32, 0x0062b023#32, 0x0122b423#32, 0x00003303#32, 0x00803383#32, 0x0062b823#32, 0x0072bc23#32, 0x0202b023#32,
  0x0202b423#32, 0x0202b823#32, 0x0202bc23#32, 0x00000293#32, 0x00001537#32, 0x04000593#32, 0x00001637#32, 0x04060613#32,
  0x00000073#32, 0xf09fe0ef#32, 0x00841c93#32, 0x018cec93#32, 0x00c49293#32, 0x005cecb3#32, 0x018b9293#32, 0x005cecb3#32,
  0x06098a63#32, 0x003b9293#32, 0x00001337#32, 0x50030313#32, 0x00530333#32, 0x00033883#32, 0x000c8693#32, 0x00090713#32,
  0x02000793#32, 0x00000813#32, 0xf51fe0ef#32, 0x017b02b3#32, 0x00529293#32, 0x00002337#32, 0x00530333#32, 0x00a33023#32,
  0x00b33423#32, 0x00c33823#32, 0x003b9293#32, 0x00001337#32, 0x50030313#32, 0x00530333#32, 0x00033803#32, 0x410a88b3#32,
  0x000c8693#32, 0x00090713#32, 0x02000793#32, 0xf0dfe0ef#32, 0x01c0006f#32, 0x000c8693#32, 0x00090713#32, 0x02000793#32,
  0x00000813#32, 0x000a8893#32, 0xef1fe0ef#32, 0x004b9293#32, 0x00001337#32, 0x60830313#32, 0x00530333#32, 0x00a33023#32,
  0x00367393#32, 0x03e39393#32, 0x0075e3b3#32, 0x00733423#32, 0x00265393#32, 0x017393b3#32, 0x007c6c33#32, 0x001b8b93#32,
  0xed4be4e3#32, 0x000012b7#32, 0x60028293#32, 0x1782bc23#32, 0x00000293#32, 0x00001537#32, 0x60050513#32, 0x18000593#32,
  0x00001637#32, 0x04060613#32, 0x00000073#32, 0xdf9fe0ef#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32,
  0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32, 0x07010113#32,
  0x00008067#32
]
theorem codeAt_SG_wots_leaf_sign : CodeAt signImage 0x2108#64 SG_CODE_wots_leaf_sign := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1090).take 145 = SG_CODE_wots_leaf_sign := by decide +kernel
  exact h ▸ List.take_prefix 145 (signImage.code.drop 1090)
def SG_CODE_ht_sign : List (BitVec 32) := [
  0xf8010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32, 0x05a13c23#32, 0x07b13023#32, 0x00000413#32, 0x010004b7#32,
  0xcb048493#32, 0x00741293#32, 0x005484b3#32, 0x0004bd83#32, 0x0604b283#32, 0x00001337#32, 0x10030313#32, 0x00033383#32,
  0x0053de33#32, 0x00100e93#32, 0x01be9eb3#32, 0xfffe8e93#32, 0x01de7933#32, 0x01b282b3#32, 0x0053d9b3#32, 0x00040513#32,
  0x00194593#32, 0x00098613#32, 0x00000693#32, 0xd31ff0ef#32, 0x000022b7#32, 0xa0028293#32, 0x00a2b023#32, 0x00b2b423#32,
  0x00c2b823#32, 0x0584b303#32, 0x00100393#32, 0x006393b3#32, 0xfff38393#32, 0x00757b33#32, 0x000012b7#32, 0x0132b423#32,
  0x00001337#32, 0x08030313#32, 0x00033383#32, 0x0072b823#32, 0x00833383#32, 0x0072bc23#32, 0x01033383#32, 0x0272b023#32,
  0x01833383#32, 0x0272b423#32, 0x0202b823#32, 0x0202bc23#32, 0x00841b93#32, 0x024beb93#32, 0x00c91293#32, 0x005bebb3#32,
  0x00000a13#32, 0x0684ba83#32, 0x000012b7#32, 0x018a1313#32, 0x006be333#32, 0x0062b023#32, 0x00000293#32, 0x00001537#32,
  0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0x00040513#32, 0x00100593#32, 0x000b0613#32, 0x820ff0ef#32,
  0x00051a63#32, 0x001a0a13#32, 0xfd5a60e3#32, 0x00100513#32, 0x1840006f#32, 0x00341293#32, 0x00001337#32, 0x0c030313#32,
  0x00530333#32, 0x01433023#32, 0x00000a13#32, 0x0084ba83#32, 0x00194293#32, 0x005a1e63#32, 0x000022b7#32, 0xa0028293#32,
  0x0002bb03#32, 0x0082bb83#32, 0x0102bc03#32, 0x0280006f#32, 0x00040513#32, 0x000a0593#32, 0x00098613#32, 0x412a06b3#32,
  0x0016b693#32, 0xc19ff0ef#32, 0x00050b13#32, 0x00058b93#32, 0x00060c13#32, 0x00000c93#32, 0x000a0d13#32, 0x019952b3#32,
  0x0012c293#32, 0x025d1c63#32, 0x0784b303#32, 0x01930333#32, 0x00531313#32, 0x000023b7#32, 0x00730333#32, 0x000b0e13#32,
  0x000c9863#32, 0x0584be83#32, 0x01de5e33#32, 0x01de1e33#32, 0x01c33023#32, 0x01733423#32, 0x01833823#32, 0x001d7293#32,
  0x02029263#32, 0x005c9293#32, 0x00002337#32, 0xb0030313#32, 0x00530333#32, 0x01633023#32, 0x01733423#32, 0x01833823#32,
  0x09c0006f#32, 0x005c9293#32, 0x00002337#32, 0xb0030313#32, 0x00530333#32, 0x00033603#32, 0x00833683#32, 0x01033703#32,
  0x000b0793#32, 0x000b8813#32, 0x000c0893#32, 0x001d5d13#32, 0x001c8c93#32, 0x00841513#32, 0x02056513#32, 0x00cc9293#32,
  0x00556533#32, 0x010d1293#32, 0x00556533#32, 0x00098593#32, 0xb91fe0ef#32, 0x01bc8c63#32, 0xb49fe0ef#32, 0x00050b13#32,
  0x00058b93#32, 0x00060c13#32, 0xf35ff06f#32, 0x000012b7#32, 0x04028293#32, 0x00001337#32, 0x08030313#32, 0x0002b383#32,
  0x00733023#32, 0x0082b383#32, 0x00733423#32, 0x0102b383#32, 0x00733823#32, 0x0182b383#32, 0x00733c23#32, 0x001a0a13#32,
  0xeb5a68e3#32, 0x00140413#32, 0x00400293#32, 0xd65468e3#32, 0x00000513#32, 0x00013083#32, 0x00813403#32, 0x01013483#32,
  0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32,
  0x05813d03#32, 0x06013d83#32, 0x08010113#32, 0x00008067#32
]
theorem codeAt_SG_ht_sign : CodeAt signImage 0x234c#64 SG_CODE_ht_sign := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1235).take 196 = SG_CODE_ht_sign := by decide +kernel
  exact h ▸ List.take_prefix 196 (signImage.code.drop 1235)

/-! ### VF labels and function slices -/
abbrev VF_PC_start : BitVec 64 := 0x1000#64
abbrev VF_PC_ver_fail : BitVec 64 := 0x1094#64
abbrev VF_PC_hout_nodem : BitVec 64 := 0x10a0#64
abbrev VF_PC_hout_nodec : BitVec 64 := 0x10a8#64
abbrev VF_PC_hout_body : BitVec 64 := 0x10ac#64
abbrev VF_PC_hash_merge_m : BitVec 64 := 0x10e0#64
abbrev VF_PC_hash_merge_c : BitVec 64 := 0x10f8#64
abbrev VF_PC_run_chain_c : BitVec 64 := 0x1134#64
abbrev VF_PC_run_chain_c_loop : BitVec 64 := 0x1150#64
abbrev VF_PC_run_chain_c_done : BitVec 64 := 0x1190#64
abbrev VF_PC_unrank_shape : BitVec 64 := 0x1194#64
abbrev VF_PC_unrank_k_loop : BitVec 64 := 0x11c4#64
abbrev VF_PC_unrank_hi_ok : BitVec 64 := 0x11d4#64
abbrev VF_PC_unrank_d_loop : BitVec 64 := 0x11dc#64
abbrev VF_PC_unrank_pick_done : BitVec 64 := 0x11f8#64
abbrev VF_PC_check_hmsg : BitVec 64 := 0x1218#64
abbrev VF_PC_check_hmsg_fail : BitVec 64 := 0x1258#64
abbrev VF_PC_decode_hmsg : BitVec 64 := 0x1260#64
abbrev VF_PC_dec_edges_loop : BitVec 64 := 0x12c8#64
abbrev VF_PC_dec_gl_hi_loop : BitVec 64 := 0x1338#64
abbrev VF_PC_dec_gl_mid_loop : BitVec 64 := 0x136c#64
abbrev VF_PC_dec_gl_lo_loop : BitVec 64 := 0x13bc#64
abbrev VF_PC_wots_eval_digest : BitVec 64 := 0x143c#64
abbrev VF_PC_wed_extract : BitVec 64 := 0x14c0#64
abbrev VF_PC_wed_lo_loop : BitVec 64 := 0x14dc#64
abbrev VF_PC_wed_hi_loop : BitVec 64 := 0x14fc#64
abbrev VF_PC_wed_fail : BitVec 64 := 0x1538#64
abbrev VF_PC_divmod_u32 : BitVec 64 := 0x1544#64
abbrev VF_PC_divmod_loop : BitVec 64 := 0x1558#64
abbrev VF_PC_bit_get : BitVec 64 := 0x1580#64
abbrev VF_PC_load_le_bytes : BitVec 64 := 0x15d4#64
abbrev VF_PC_load_le_loop : BitVec 64 := 0x15e4#64
abbrev VF_PC_unpack_sig : BitVec 64 := 0x1604#64
abbrev VF_PC_us_tail_load : BitVec 64 := 0x163c#64
abbrev VF_PC_us_q13_grp : BitVec 64 := 0x1668#64
abbrev VF_PC_us_q13_inner : BitVec 64 := 0x1680#64
abbrev VF_PC_us_q10_inner : BitVec 64 := 0x16b8#64
abbrev VF_PC_us_chk_top : BitVec 64 := 0x16e8#64
abbrev VF_PC_us_mid_zero : BitVec 64 := 0x17d4#64
abbrev VF_PC_us_mid_copy : BitVec 64 := 0x17f8#64
abbrev VF_PC_us_chain_loop : BitVec 64 := 0x1828#64
abbrev VF_PC_us_merkle_loop : BitVec 64 := 0x187c#64
abbrev VF_PC_us_chk15 : BitVec 64 := 0x1890#64
abbrev VF_PC_us_chk25 : BitVec 64 := 0x18a0#64
abbrev VF_PC_us_chk34 : BitVec 64 := 0x18b0#64
abbrev VF_PC_us_m_uncarried : BitVec 64 := 0x18c0#64
abbrev VF_PC_us_m_carried : BitVec 64 := 0x1904#64
abbrev VF_PC_us_m_next : BitVec 64 := 0x197c#64
abbrev VF_PC_us_invalid : BitVec 64 := 0x1990#64
abbrev VF_PC_us_exit : BitVec 64 := 0x1994#64
abbrev VF_PC_bgs_verify : BitVec 64 := 0x19b8#64
abbrev VF_PC_bv_round_loop : BitVec 64 := 0x1a0c#64
abbrev VF_PC_bv_chk5 : BitVec 64 := 0x1a4c#64
abbrev VF_PC_bv_chk11 : BitVec 64 := 0x1a64#64
abbrev VF_PC_bv_is_gl : BitVec 64 := 0x1a80#64
abbrev VF_PC_bv_shape_done : BitVec 64 := 0x1a90#64
abbrev VF_PC_bv_no_guard : BitVec 64 := 0x1b1c#64
abbrev VF_PC_bv_do_leaf : BitVec 64 := 0x1b28#64
abbrev VF_PC_bv_climb_loop : BitVec 64 := 0x1b68#64
abbrev VF_PC_bv_sib_left : BitVec 64 := 0x1c84#64
abbrev VF_PC_bv_do_merge : BitVec 64 := 0x1c9c#64
abbrev VF_PC_bv_top5_swap : BitVec 64 := 0x1d2c#64
abbrev VF_PC_bv_top5_hash : BitVec 64 := 0x1d44#64
abbrev VF_PC_bv_top_loop : BitVec 64 := 0x1d70#64
abbrev VF_PC_bv_top_swap : BitVec 64 := 0x1db0#64
abbrev VF_PC_bv_top_hash : BitVec 64 := 0x1dc8#64
abbrev VF_PC_bv_top_done : BitVec 64 := 0x1e0c#64
abbrev VF_PC_ht_verify : BitVec 64 := 0x1e78#64
abbrev VF_PC_hv_layer_loop : BitVec 64 := 0x1eb0#64
abbrev VF_PC_hv_wbuf_zero : BitVec 64 := 0x1f98#64
abbrev VF_PC_hv_wots_loop : BitVec 64 := 0x1fe0#64
abbrev VF_PC_hv_xmss_loop : BitVec 64 := 0x20b4#64
abbrev VF_PC_hv_no_splice : BitVec 64 := 0x20d8#64
abbrev VF_PC_hv_xmss_swap : BitVec 64 := 0x2100#64
abbrev VF_PC_hv_xmss_hash : BitVec 64 := 0x2118#64
abbrev VF_PC_hv_xmss_done : BitVec 64 := 0x215c#64
abbrev VF_PC_hv_check_pk : BitVec 64 := 0x219c#64
abbrev VF_PC_hv_fail : BitVec 64 := 0x21c0#64
abbrev VF_PC_hv_exit : BitVec 64 := 0x21c4#64
def VF_CODE_start : List (BitVec 32) := [
  0x1fc010ef#32, 0x08051863#32, 0x000012b7#32, 0x0a028293#32, 0x0002b303#32, 0x0082b383#32, 0x0102be03#32, 0x008e1e13#32,
  0x003e6e13#32, 0x00001eb7#32, 0x01ceb023#32, 0x000eb423#32, 0x006eb823#32, 0x007ebc23#32, 0x03003303#32, 0x026eb023#32,
  0x03803303#32, 0x026eb423#32, 0x04003303#32, 0x026eb823#32, 0x04803303#32, 0x026ebc23#32, 0x00000293#32, 0x00001537#32,
  0x04000593#32, 0x00001637#32, 0x06060613#32, 0x00000073#32, 0x1a8000ef#32, 0x02050063#32, 0x1e8000ef#32, 0x13d000ef#32,
  0x5f9000ef#32, 0x00051863#32, 0x00100293#32, 0x00000513#32, 0x00000073#32, 0x00100293#32, 0x00100513#32, 0x00000073#32
]
theorem codeAt_VF_start : CodeAt verifyImage 0x1000#64 VF_CODE_start := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 0).take 40 = VF_CODE_start := by decide +kernel
  exact h ▸ List.take_prefix 40 (verifyImage.code.drop 0)
theorem codeAt_VF_hout_nodem : CodeAt verifyImage 0x10a0#64 CODE_hout_nodem := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 40).take 2 = CODE_hout_nodem := by decide +kernel
  exact h ▸ List.take_prefix 2 (verifyImage.code.drop 40)
theorem codeAt_VF_hout_nodec : CodeAt verifyImage 0x10a8#64 CODE_hout_nodec := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 42).take 14 = CODE_hout_nodec := by decide +kernel
  exact h ▸ List.take_prefix 14 (verifyImage.code.drop 42)
def VF_CODE_hash_merge_m : List (BitVec 32) := [
  0x03d71393#32, 0x0076e6b3#32, 0x03d89393#32, 0x00786833#32, 0x00000713#32, 0x00000893#32
]
theorem codeAt_VF_hash_merge_m : CodeAt verifyImage 0x10e0#64 VF_CODE_hash_merge_m := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 56).take 6 = VF_CODE_hash_merge_m := by decide +kernel
  exact h ▸ List.take_prefix 6 (verifyImage.code.drop 56)
theorem codeAt_VF_hash_merge_c : CodeAt verifyImage 0x10f8#64 CODE_hash_merge_c := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 62).take 15 = CODE_hash_merge_c := by decide +kernel
  exact h ▸ List.take_prefix 15 (verifyImage.code.drop 62)
def VF_CODE_run_chain_c : List (BitVec 32) := [
  0x04088e63#32, 0x00008f13#32, 0x00001fb7#32, 0x00efb423#32, 0x020fb023#32, 0x020fb423#32, 0x020fbc23#32, 0x00f81333#32,
  0x00d36333#32, 0x006fb023#32, 0x00afb823#32, 0x00bfbc23#32, 0x02cfb823#32, 0x00000293#32, 0x000f8513#32, 0x04000593#32,
  0x040f8613#32, 0x00000073#32, 0xf2dff0ef#32, 0x00180813#32, 0xfff88893#32, 0xfc0894e3#32, 0x000f0067#32, 0x00008067#32
]
theorem codeAt_VF_run_chain_c : CodeAt verifyImage 0x1134#64 VF_CODE_run_chain_c := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 77).take 24 = VF_CODE_run_chain_c := by decide +kernel
  exact h ▸ List.take_prefix 24 (verifyImage.code.drop 77)
theorem codeAt_VF_unrank_shape : CodeAt verifyImage 0x1194#64 CODE_unrank_shape := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 101).take 33 = CODE_unrank_shape := by decide +kernel
  exact h ▸ List.take_prefix 33 (verifyImage.code.drop 101)
theorem codeAt_VF_check_hmsg : CodeAt verifyImage 0x1218#64 CODE_check_hmsg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 134).take 18 = CODE_check_hmsg := by decide +kernel
  exact h ▸ List.take_prefix 18 (verifyImage.code.drop 134)
theorem codeAt_VF_decode_hmsg : CodeAt verifyImage 0x1260#64 CODE_decode_hmsg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 152).take 119 = CODE_decode_hmsg := by decide +kernel
  exact h ▸ List.take_prefix 119 (verifyImage.code.drop 152)
theorem codeAt_VF_wots_eval_digest : CodeAt verifyImage 0x143c#64 CODE_wots_eval_digest := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 271).take 66 = CODE_wots_eval_digest := by decide +kernel
  exact h ▸ List.take_prefix 66 (verifyImage.code.drop 271)
def VF_CODE_divmod_u32 : List (BitVec 32) := [
  0x000022b7#32, 0x99828293#32, 0x00002337#32, 0x90030313#32, 0x00000393#32, 0x0002be03#32, 0x02039e93#32, 0x01ceeeb3#32,
  0x02aedf33#32, 0x02aef3b3#32, 0x01e2b023#32, 0xff828293#32, 0xfe62f2e3#32, 0x00038513#32, 0x00008067#32
]
theorem codeAt_VF_divmod_u32 : CodeAt verifyImage 0x1544#64 VF_CODE_divmod_u32 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 337).take 15 = VF_CODE_divmod_u32 := by decide +kernel
  exact h ▸ List.take_prefix 15 (verifyImage.code.drop 337)
def VF_CODE_bit_get : List (BitVec 32) := [
  0x00355293#32, 0x00757313#32, 0x000023b7#32, 0x80038393#32, 0x005383b3#32, 0x0003ce03#32, 0x0013ce83#32, 0x008e9e93#32,
  0x01de6e33#32, 0x0023ce83#32, 0x010e9e93#32, 0x01de6e33#32, 0x0033ce83#32, 0x018e9e93#32, 0x01de6e33#32, 0x006e5e33#32,
  0x00100e93#32, 0x00be9eb3#32, 0xfffe8e93#32, 0x01de7533#32, 0x00008067#32
]
theorem codeAt_VF_bit_get : CodeAt verifyImage 0x1580#64 VF_CODE_bit_get := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 352).take 21 = VF_CODE_bit_get := by decide +kernel
  exact h ▸ List.take_prefix 21 (verifyImage.code.drop 352)
def VF_CODE_load_le_bytes : List (BitVec 32) := [
  0x00050293#32, 0x00000513#32, 0x00000313#32, 0x00000393#32, 0x00728e33#32, 0x000e4e83#32, 0x006e9eb3#32, 0x01d56533#32,
  0x00830313#32, 0x00138393#32, 0xfeb3e4e3#32, 0x00008067#32
]
theorem codeAt_VF_load_le_bytes : CodeAt verifyImage 0x15d4#64 VF_CODE_load_le_bytes := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 373).take 12 = VF_CODE_load_le_bytes := by decide +kernel
  exact h ▸ List.take_prefix 12 (verifyImage.code.drop 373)
def VF_CODE_unpack_sig : List (BitVec 32) := [
  0xfc010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x00001437#32, 0xb3740413#32, 0x000024b7#32, 0x90048493#32, 0x00000913#32, 0x01400993#32, 0x00040513#32, 0x00400593#32,
  0xf91ff0ef#32, 0x00a4b023#32, 0x00440413#32, 0x00848493#32, 0x00190913#32, 0xff3962e3#32, 0x00000413#32, 0x00d00493#32,
  0x00002937#32, 0x48c27537#32, 0x39550513#32, 0xed5ff0ef#32, 0x00000293#32, 0x00d00313#32, 0x00500393#32, 0x02757e33#32,
  0x02755533#32, 0x01c93823#32, 0x02090913#32, 0x00128293#32, 0xfe62e6e3#32, 0x00140413#32, 0xfc9466e3#32, 0x00950537#32,
  0x2f950513#32, 0xe9dff0ef#32, 0x00000293#32, 0x00900313#32, 0x00500393#32, 0x02757e33#32, 0x02755533#32, 0x01c93823#32,
  0x02090913#32, 0x00128293#32, 0xfe62e6e3#32, 0x02757a33#32, 0x000022b7#32, 0x93828293#32, 0x00002337#32, 0x9a030313#32,
  0x00000393#32, 0x0002be03#32, 0x01c3e3b3#32, 0x00828293#32, 0xfe62eae3#32, 0x28039c63#32, 0x000022b7#32, 0x90028293#32,
  0x0002b303#32, 0x0082b383#32, 0x02039393#32, 0x00736333#32, 0x0102b383#32, 0x0182be03#32, 0x020e1e13#32, 0x01c3e3b3#32,
  0x0202be03#32, 0x0282be83#32, 0x020e9e93#32, 0x01de6e33#32, 0x0302be83#32, 0x07f37a93#32, 0x00735f13#32, 0x03939f93#32,
  0x01ff6f33#32, 0x000012b7#32, 0x0a028293#32, 0x01e2b023#32, 0x0073df13#32, 0x039e1f93#32, 0x01ff6f33#32, 0x01e2b423#32,
  0x007e5f13#32, 0x001f7f13#32, 0x01e2b823#32, 0x000012b7#32, 0x0c028293#32, 0x008e5f13#32, 0x029f1f13#32, 0x029f5f13#32,
  0x01e2b023#32, 0x01fe5f13#32, 0x028f1f13#32, 0x028f5f13#32, 0x01e2b423#32, 0x037e5f13#32, 0x7ffeff93#32, 0x009f9f93#32,
  0x01ff6f33#32, 0x014a1a13#32, 0x014f6f33#32, 0x01e2b823#32, 0x00bedf13#32, 0x02bf1f13#32, 0x02bf5f13#32, 0x01e2bc23#32,
  0x000022b7#32, 0x80028293#32, 0x00002337#32, 0x8c030313#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x000012b7#32,
  0xa8c28293#32, 0x00002337#32, 0x80030313#32, 0x00000393#32, 0x0ab00e13#32, 0x00728eb3#32, 0x000ecf03#32, 0x00730eb3#32,
  0x01ee8023#32, 0x00138393#32, 0xffc3e6e3#32, 0x0b5305a3#32, 0x05000413#32, 0x000024b7#32, 0x00000913#32, 0x08800993#32,
  0x00000a13#32, 0x00040513#32, 0x00800593#32, 0xda5ff0ef#32, 0x00a4b023#32, 0x00840513#32, 0x00700593#32, 0xd95ff0ef#32,
  0x00050a93#32, 0x000a0513#32, 0x00600593#32, 0xd31ff0ef#32, 0x03851513#32, 0x00aaeab3#32, 0x0154b423#32, 0x00f40413#32,
  0x02048493#32, 0x006a0a13#32, 0x00190913#32, 0xfb396ce3#32, 0x00000913#32, 0x02a00993#32, 0x00000a93#32, 0x00500293#32,
  0x00591663#32, 0x00d00a93#32, 0x0780006f#32, 0x00f00293#32, 0x00591663#32, 0x00e00a93#32, 0x0680006f#32, 0x01900293#32,
  0x00591663#32, 0x00d00a93#32, 0x0580006f#32, 0x02200293#32, 0x00591663#32, 0x00b00a93#32, 0x0480006f#32, 0x00040513#32,
  0x00800593#32, 0xd0dff0ef#32, 0x00a4b023#32, 0x00840513#32, 0x00600593#32, 0xcfdff0ef#32, 0x00050a93#32, 0x000a0513#32,
  0x00d00593#32, 0xc99ff0ef#32, 0x03051513#32, 0x00aaeab3#32, 0x0154b423#32, 0x00e40413#32, 0x00da0a13#32, 0x07c0006f#32,
  0x00040513#32, 0x00800593#32, 0xcc9ff0ef#32, 0x02a13c23#32, 0x00840513#32, 0x00400593#32, 0xcb9ff0ef#32, 0x00050f93#32,
  0x01f4bc23#32, 0x000a0513#32, 0x01d00293#32, 0x415285b3#32, 0xc4dff0ef#32, 0x03813303#32, 0x0184b383#32, 0x0004bc23#32,
  0x02051513#32, 0x00a3e3b3#32, 0x01531e33#32, 0x01c4b023#32, 0x04000e93#32, 0x415e8eb3#32, 0x01d35f33#32, 0x01539fb3#32,
  0x01ff6f33#32, 0x01e4b423#32, 0x00c40413#32, 0x01d00293#32, 0x415282b3#32, 0x005a0a33#32, 0x02048493#32, 0x00190913#32,
  0xef396ce3#32, 0x00000513#32, 0x0080006f#32, 0x00100513#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32,
  0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x04010113#32, 0x00008067#32
]
theorem codeAt_VF_unpack_sig : CodeAt verifyImage 0x1604#64 VF_CODE_unpack_sig := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 385).take 237 = VF_CODE_unpack_sig := by decide +kernel
  exact h ▸ List.take_prefix 237 (verifyImage.code.drop 385)
def VF_CODE_bgs_verify : List (BitVec 32) := [
  0xf9010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32, 0x05a13c23#32, 0x07b13023#32, 0x000012b7#32, 0x10028293#32,
  0x0002ba03#32, 0x00000493#32, 0x00000913#32, 0x00000993#32, 0x00b00413#32, 0x00341293#32, 0x00001337#32, 0x17030313#32,
  0x00530333#32, 0x00033a83#32, 0x00001337#32, 0x11030313#32, 0x00530333#32, 0x00033b03#32, 0x00400b93#32, 0x00100c13#32,
  0x00000f93#32, 0x00041863#32, 0x00000c13#32, 0x00000c93#32, 0x0480006f#32, 0x00500293#32, 0x00541a63#32, 0x00200c13#32,
  0x01500c93#32, 0x00100f93#32, 0x0300006f#32, 0x00b00293#32, 0x00541c63#32, 0x00300b93#32, 0x00300c13#32, 0x02e00c93#32,
  0x00100f93#32, 0x0140006f#32, 0x00241c93#32, 0x00500293#32, 0x00546463#32, 0x001c8c93#32, 0x080f8663#32, 0xfffc8293#32,
  0x00529293#32, 0x00002337#32, 0x00530333#32, 0x00033503#32, 0x00833583#32, 0x01033603#32, 0x010002b7#32, 0xed028293#32,
  0x003c1313#32, 0x006282b3#32, 0x017282b3#32, 0x0002c383#32, 0x00641293#32, 0x003b9313#32, 0x006282b3#32, 0x00001337#32,
  0x20030313#32, 0x006282b3#32, 0x0002b883#32, 0x41138833#32, 0x00841693#32, 0x0046e693#32, 0x00ca9293#32, 0x0056e6b3#32,
  0x014b1293#32, 0x0056e6b3#32, 0x000a0713#32, 0x01800793#32, 0xe2cff0ef#32, 0x00060713#32, 0x00058693#32, 0x00050613#32,
  0x0100006f#32, 0x00000613#32, 0x00000693#32, 0x00000713#32, 0x00841513#32, 0x00856513#32, 0x00ca9293#32, 0x00556533#32,
  0x014b1293#32, 0x00556533#32, 0x000a0593#32, 0x00048793#32, 0x00090813#32, 0x00098893#32, 0xda8ff0ef#32, 0xd54ff0ef#32,
  0x00050493#32, 0x00058913#32, 0x00060993#32, 0x00000d13#32, 0xfffb8d93#32, 0x41ad8db3#32, 0x01ab52b3#32, 0x01000337#32,
  0xed030313#32, 0x003c1393#32, 0x00730333#32, 0x01b30333#32, 0x00034883#32, 0x00841693#32, 0x00c6e693#32, 0x00ca9313#32,
  0x0066e6b3#32, 0x014d9313#32, 0x0066e6b3#32, 0x01729313#32, 0x0066e6b3#32, 0x00048513#32, 0x00090593#32, 0x00098613#32,
  0x000a0713#32, 0x01c00793#32, 0x00000813#32, 0xd70ff0ef#32, 0x00050493#32, 0x00058913#32, 0x00060993#32, 0x01bc82b3#32,
  0x00529293#32, 0x00002337#32, 0x00530333#32, 0x00033503#32, 0x00833583#32, 0x01033603#32, 0x01000337#32, 0xed030313#32,
  0x003c1393#32, 0x00730333#32, 0x01b30333#32, 0x00034383#32, 0x00641293#32, 0x003d9313#32, 0x006282b3#32, 0x00001337#32,
  0x20030313#32, 0x006282b3#32, 0x0002b883#32, 0x41138833#32, 0x01ab52b3#32, 0x0012c293#32, 0x00841693#32, 0x00c6e693#32,
  0x00ca9313#32, 0x0066e6b3#32, 0x014d9313#32, 0x0066e6b3#32, 0x01729313#32, 0x0066e6b3#32, 0x000a0713#32, 0x01c00793#32,
  0xcdcff0ef#32, 0x01ab52b3#32, 0x0012f313#32, 0x02031063#32, 0x00050793#32, 0x00058813#32, 0x00060893#32, 0x00048613#32,
  0x00090693#32, 0x00098713#32, 0x01c0006f#32, 0x00060713#32, 0x00058693#32, 0x00050613#32, 0x00048793#32, 0x00090813#32,
  0x00098893#32, 0x0012d293#32, 0x00841513#32, 0x01056513#32, 0x00ca9313#32, 0x00656533#32, 0x014d9313#32, 0x00656533#32,
  0x01729313#32, 0x00656533#32, 0x000a0593#32, 0xc34ff0ef#32, 0xbe0ff0ef#32, 0x00050493#32, 0x00058913#32, 0x00060993#32,
  0x001d0d13#32, 0xe97d66e3#32, 0xfff40413#32, 0xd20454e3#32, 0x000012b7#32, 0x10828293#32, 0x0002ba83#32, 0x00003337#32,
  0x0e030313#32, 0x00033383#32, 0x00833e03#32, 0x01033e83#32, 0x001aff13#32, 0x020f1063#32, 0x00048613#32, 0x00090693#32,
  0x00098713#32, 0x00038793#32, 0x000e0813#32, 0x000e8893#32, 0x01c0006f#32, 0x00038613#32, 0x000e0693#32, 0x000e8713#32,
  0x00048793#32, 0x00090813#32, 0x00098893#32, 0x001ada93#32, 0x00ca9513#32, 0x51456513#32, 0x000a0593#32, 0xba4ff0ef#32,
  0xb48ff0ef#32, 0x00050493#32, 0x00058913#32, 0x00060993#32, 0x00000413#32, 0x00500b13#32, 0x08840293#32, 0x00529293#32,
  0x00002337#32, 0x00530333#32, 0x00033383#32, 0x00833e03#32, 0x01033e83#32, 0x001aff13#32, 0x020f1063#32, 0x00048613#32,
  0x00090693#32, 0x00098713#32, 0x00038793#32, 0x000e0813#32, 0x000e8893#32, 0x01c0006f#32, 0x00038613#32, 0x000e0693#32,
  0x000e8713#32, 0x00048793#32, 0x00090813#32, 0x00098893#32, 0x001ada93#32, 0x00400293#32, 0x408282b3#32, 0x00829513#32,
  0x01456513#32, 0x00ca9313#32, 0x00656533#32, 0x000a0593#32, 0xaf8ff0ef#32, 0x00400293#32, 0x00540e63#32, 0xaacff0ef#32,
  0x00050493#32, 0x00058913#32, 0x00060993#32, 0x00140413#32, 0xf76464e3#32, 0x000012b7#32, 0x04028293#32, 0x00001337#32,
  0x08030313#32, 0x0002b383#32, 0x00733023#32, 0x0082b383#32, 0x00733423#32, 0x0102b383#32, 0x00733823#32, 0x0182b383#32,
  0x00733c23#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32,
  0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32, 0x05813d03#32, 0x06013d83#32, 0x07010113#32, 0x00008067#32
]
theorem codeAt_VF_bgs_verify : CodeAt verifyImage 0x19b8#64 VF_CODE_bgs_verify := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 622).take 304 = VF_CODE_bgs_verify := by decide +kernel
  exact h ▸ List.take_prefix 304 (verifyImage.code.drop 622)
def VF_CODE_ht_verify : List (BitVec 32) := [
  0xf9010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32, 0x05a13c23#32, 0x00000413#32, 0x010004b7#32, 0xcb048493#32,
  0x00741293#32, 0x005484b3#32, 0x0604b283#32, 0x0004b303#32, 0x000013b7#32, 0x10038393#32, 0x0003be03#32, 0x005e5eb3#32,
  0x00100f13#32, 0x006f1f33#32, 0xffff0f13#32, 0x01eef933#32, 0x006282b3#32, 0x005e59b3#32, 0x000012b7#32, 0x0c028293#32,
  0x00341313#32, 0x006282b3#32, 0x0002b383#32, 0x00841e13#32, 0x024e6e13#32, 0x00c91e93#32, 0x01de6e33#32, 0x01839e93#32,
  0x01de6e33#32, 0x000012b7#32, 0x01c2b023#32, 0x0132b423#32, 0x00001337#32, 0x08030313#32, 0x00033383#32, 0x0072b823#32,
  0x00833383#32, 0x0072bc23#32, 0x01033383#32, 0x0272b023#32, 0x01833383#32, 0x0272b423#32, 0x0202b823#32, 0x0202bc23#32,
  0x00000293#32, 0x00001537#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0x00040513#32, 0x00000593#32,
  0x00000613#32, 0xcc0ff0ef#32, 0x24050063#32, 0x00058a13#32, 0x000012b7#32, 0x60028293#32, 0x00001337#32, 0x78030313#32,
  0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x00841293#32, 0x01c2e293#32, 0x00c91313#32, 0x0062e2b3#32, 0x01899313#32,
  0x0062e2b3#32, 0x00001337#32, 0x60030313#32, 0x00533023#32, 0x0104bb03#32, 0x0184bb83#32, 0x0704bc83#32, 0x0784bd03#32,
  0x00000c13#32, 0x00000a93#32, 0x015c82b3#32, 0x00529293#32, 0x00002337#32, 0x00530333#32, 0x00033503#32, 0x00833583#32,
  0x01033603#32, 0x003a9293#32, 0x00001337#32, 0x50030313#32, 0x00530333#32, 0x00033803#32, 0xfffb8393#32, 0x410388b3#32,
  0x00841693#32, 0x0186e693#32, 0x00c91293#32, 0x0056e6b3#32, 0x018a9293#32, 0x0056e6b3#32, 0x00098713#32, 0x02000793#32,
  0x8fcff0ef#32, 0x004a9293#32, 0x00001337#32, 0x60830313#32, 0x00530333#32, 0x00a33023#32, 0x00367393#32, 0x03e39393#32,
  0x0075e3b3#32, 0x00733423#32, 0x00265393#32, 0x015393b3#32, 0x007c6c33#32, 0x001a8a93#32, 0xf76ae8e3#32, 0x000012b7#32,
  0x60028293#32, 0x1782bc23#32, 0x00000293#32, 0x00001537#32, 0x60050513#32, 0x18000593#32, 0x00001637#32, 0x04060613#32,
  0x00000073#32, 0x804ff0ef#32, 0x00050b93#32, 0x00058c13#32, 0x00060c93#32, 0x0004bb03#32, 0x00000a93#32, 0x015d02b3#32,
  0x00529293#32, 0x00002337#32, 0x00530333#32, 0x00033383#32, 0x00833e03#32, 0x01033e83#32, 0x000a9463#32, 0x0143e3b3#32,
  0x01595f33#32, 0x001f7f93#32, 0x020f9063#32, 0x000b8613#32, 0x000c0693#32, 0x000c8713#32, 0x00038793#32, 0x000e0813#32,
  0x000e8893#32, 0x01c0006f#32, 0x00038613#32, 0x000e0693#32, 0x000e8713#32, 0x000b8793#32, 0x000c0813#32, 0x000c8893#32,
  0x001a8293#32, 0x001f5313#32, 0x00841513#32, 0x02056513#32, 0x00c29393#32, 0x00756533#32, 0x01031393#32, 0x00756533#32,
  0x00098593#32, 0xfa5fe0ef#32, 0x001a8a93#32, 0x016a8c63#32, 0xf59fe0ef#32, 0x00050b93#32, 0x00058c13#32, 0x00060c93#32,
  0xf5dff06f#32, 0x00300293#32, 0x02540e63#32, 0x000012b7#32, 0x04028293#32, 0x00001337#32, 0x08030313#32, 0x0002b383#32,
  0x00733023#32, 0x0082b383#32, 0x00733423#32, 0x0102b383#32, 0x00733823#32, 0x0182b383#32, 0x00733c23#32, 0x00140413#32,
  0xd19ff06f#32, 0xf05fe0ef#32, 0x03d61293#32, 0x0055e5b3#32, 0x02003303#32, 0x02803383#32, 0x00651863#32, 0x00759663#32,
  0x00000513#32, 0x0080006f#32, 0x00100513#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32,
  0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32, 0x05813d03#32, 0x07010113#32,
  0x00008067#32
]
theorem codeAt_VF_ht_verify : CodeAt verifyImage 0x1e78#64 VF_CODE_ht_verify := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 926).take 225 = VF_CODE_ht_verify := by decide +kernel
  exact h ▸ List.take_prefix 225 (verifyImage.code.drop 926)

end ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
