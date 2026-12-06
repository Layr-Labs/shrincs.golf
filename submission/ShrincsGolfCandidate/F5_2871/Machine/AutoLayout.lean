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
abbrev KG_PC_kg_wbuf_zero : BitVec 64 := 0x1018#64
abbrev KG_PC_kg_wots_loop : BitVec 64 := 0x1040#64
abbrev KG_PC_kg_stack_loop : BitVec 64 := 0x1138#64
abbrev KG_PC_kg_stack_merge : BitVec 64 := 0x1160#64
abbrev KG_PC_kg_leaf_next : BitVec 64 := 0x11c0#64
abbrev KG_PC_hout_nodec : BitVec 64 := 0x11e4#64
abbrev KG_PC_hout_nodem : BitVec 64 := 0x121c#64
abbrev KG_PC_hash_merge_m : BitVec 64 := 0x1254#64
abbrev KG_PC_run_chain_c : BitVec 64 := 0x12a4#64
abbrev KG_PC_run_chain_c_loop : BitVec 64 := 0x12c8#64
abbrev KG_PC_run_chain_c_done : BitVec 64 := 0x133c#64
def KG_CODE_start : List (BitVec 32) := [
  0x00000413#32, 0x10000493#32, 0x000012b7#32, 0x60028293#32, 0x00001337#32, 0x78030313#32, 0x0002b023#32, 0x00828293#32,
  0xfe62ece3#32, 0x00c41293#32, 0x31c2e293#32, 0x00001337#32, 0x60030313#32, 0x00533023#32, 0x00000993#32, 0x00000913#32,
  0x000012b7#32, 0x00c41313#32, 0x30536313#32, 0x01891393#32, 0x00736333#32, 0x0062b023#32, 0x0002b423#32, 0x00003303#32,
  0x00803383#32, 0x0062b823#32, 0x0072bc23#32, 0x0202b023#32, 0x0202b423#32, 0x0202b823#32, 0x0202bc23#32, 0x00000293#32,
  0x00001537#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0x150000ef#32, 0x00c41693#32, 0x3186e693#32,
  0x01891293#32, 0x0056e6b3#32, 0x00000713#32, 0x02000793#32, 0x00000813#32, 0x04400893#32, 0x1ec000ef#32, 0x00491293#32,
  0x00001337#32, 0x60830313#32, 0x00530333#32, 0x00a33023#32, 0x00367393#32, 0x03e39393#32, 0x0075e3b3#32, 0x00733423#32,
  0x00265393#32, 0x012393b3#32, 0x0079e9b3#32, 0x00190913#32, 0x01400293#32, 0xf45966e3#32, 0x000012b7#32, 0x60028293#32,
  0x1732bc23#32, 0x00000293#32, 0x00001537#32, 0x60050513#32, 0x18000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32,
  0x0fc000ef#32, 0x00050a13#32, 0x00058a93#32, 0x00060b13#32, 0x00000b93#32, 0x00040c13#32, 0x001c7293#32, 0x02029263#32,
  0x005b9293#32, 0x00002337#32, 0xb0030313#32, 0x00530333#32, 0x01433023#32, 0x01533423#32, 0x01633823#32, 0x0640006f#32,
  0x005b9293#32, 0x00002337#32, 0xb0030313#32, 0x00530333#32, 0x00033603#32, 0x00833683#32, 0x01033703#32, 0x000a0793#32,
  0x000a8813#32, 0x000b0893#32, 0x001c5c13#32, 0x001b8b93#32, 0x00cb9513#32, 0x32056513#32, 0x010c1293#32, 0x00556533#32,
  0x00000593#32, 0x0b0000ef#32, 0x074000ef#32, 0x00050a13#32, 0x00058a93#32, 0x00060b13#32, 0x00800293#32, 0xf65beee3#32,
  0x00140413#32, 0xe49462e3#32, 0x03403023#32, 0x03db1293#32, 0x005ae2b3#32, 0x02503423#32, 0x00100293#32, 0x00000513#32,
  0x00000073#32
]
theorem codeAt_KG_start : CodeAt keygenImage 0x1000#64 KG_CODE_start := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 0).take 121 = KG_CODE_start := by decide +kernel
  exact h ▸ List.take_prefix 121 (keygenImage.code.drop 0)
def CODE_hout_nodec : List (BitVec 32) := [
  0x000012b7#32, 0x04028293#32, 0x0002b503#32, 0x0082b583#32, 0x00259593#32, 0x0025d593#32, 0x0102b303#32, 0x0182b383#32,
  0x00500613#32, 0x02c37333#32, 0x02c3f3b3#32, 0x00730333#32, 0x02c37633#32, 0x00008067#32
]
theorem codeAt_KG_hout_nodec : CodeAt keygenImage 0x11e4#64 CODE_hout_nodec := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 121).take 14 = CODE_hout_nodec := by decide +kernel
  exact h ▸ List.take_prefix 14 (keygenImage.code.drop 121)
def CODE_hout_nodem : List (BitVec 32) := [
  0x000012b7#32, 0x04028293#32, 0x0002b503#32, 0x0082b583#32, 0x00359593#32, 0x0035d593#32, 0x0102b303#32, 0x0182b383#32,
  0x00500613#32, 0x02c37333#32, 0x02c3f3b3#32, 0x00730333#32, 0x02c37633#32, 0x00008067#32
]
theorem codeAt_KG_hout_nodem : CodeAt keygenImage 0x121c#64 CODE_hout_nodem := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 135).take 14 = CODE_hout_nodem := by decide +kernel
  exact h ▸ List.take_prefix 14 (keygenImage.code.drop 135)
def CODE_hash_merge_m : List (BitVec 32) := [
  0x00001337#32, 0x03d71393#32, 0x0076e3b3#32, 0x03d89e13#32, 0x01c86e33#32, 0x00a33023#32, 0x00b33423#32, 0x00c33823#32,
  0x00733c23#32, 0x02f33023#32, 0x03c33423#32, 0x02033823#32, 0x02033c23#32, 0x00000293#32, 0x00030513#32, 0x04000593#32,
  0x00001637#32, 0x04060613#32, 0x00000073#32, 0x00008067#32
]
theorem codeAt_KG_hash_merge_m : CodeAt keygenImage 0x1254#64 CODE_hash_merge_m := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 149).take 20 = CODE_hash_merge_m := by decide +kernel
  exact h ▸ List.take_prefix 20 (keygenImage.code.drop 149)
def CODE_run_chain_c : List (BitVec 32) := [
  0x08088c63#32, 0x00050e13#32, 0x00058e93#32, 0x00060f13#32, 0x00001fb7#32, 0x00efb423#32, 0x020fb023#32, 0x020fb423#32,
  0x020fbc23#32, 0x00f81333#32, 0x00d36333#32, 0x006fb023#32, 0x01cfb823#32, 0x01dfbc23#32, 0x03efb823#32, 0x00000293#32,
  0x000f8513#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0x00063e03#32, 0x00863e83#32, 0x002e9e93#32,
  0x002ede93#32, 0x01063303#32, 0x01863383#32, 0x00500f13#32, 0x03e37333#32, 0x03e3f3b3#32, 0x00730333#32, 0x03e37f33#32,
  0x00180813#32, 0xfff88893#32, 0xf8089ee3#32, 0x000e0513#32, 0x000e8593#32, 0x000f0613#32, 0x00008067#32
]
theorem codeAt_KG_run_chain_c : CodeAt keygenImage 0x12a4#64 CODE_run_chain_c := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 169).take 39 = CODE_run_chain_c := by decide +kernel
  exact h ▸ List.take_prefix 39 (keygenImage.code.drop 169)

/-! ### SG labels and function slices -/
abbrev SG_PC_start : BitVec 64 := 0x1000#64
abbrev SG_PC_sg_fts_loop : BitVec 64 := 0x1088#64
abbrev SG_PC_sg_fts_ok : BitVec 64 := 0x10bc#64
abbrev SG_PC_sg_fail : BitVec 64 := 0x10f0#64
abbrev SG_PC_hout_nodec : BitVec 64 := 0x10fc#64
abbrev SG_PC_hout_nodem : BitVec 64 := 0x1134#64
abbrev SG_PC_hash_merge_c : BitVec 64 := 0x116c#64
abbrev SG_PC_hash_merge_m : BitVec 64 := 0x11ac#64
abbrev SG_PC_run_chain_c : BitVec 64 := 0x11fc#64
abbrev SG_PC_run_chain_c_loop : BitVec 64 := 0x1220#64
abbrev SG_PC_run_chain_c_done : BitVec 64 := 0x1294#64
abbrev SG_PC_unrank_shape : BitVec 64 := 0x1298#64
abbrev SG_PC_unrank_k_loop : BitVec 64 := 0x12c8#64
abbrev SG_PC_unrank_hi_ok : BitVec 64 := 0x12d8#64
abbrev SG_PC_unrank_d_loop : BitVec 64 := 0x12e0#64
abbrev SG_PC_unrank_pick_done : BitVec 64 := 0x12fc#64
abbrev SG_PC_check_hmsg : BitVec 64 := 0x131c#64
abbrev SG_PC_check_hmsg_fail : BitVec 64 := 0x135c#64
abbrev SG_PC_decode_hmsg : BitVec 64 := 0x1364#64
abbrev SG_PC_dec_edges_loop : BitVec 64 := 0x13cc#64
abbrev SG_PC_dec_gl_hi_loop : BitVec 64 := 0x143c#64
abbrev SG_PC_dec_gl_mid_loop : BitVec 64 := 0x1470#64
abbrev SG_PC_dec_gl_lo_loop : BitVec 64 := 0x14c0#64
abbrev SG_PC_wots_eval_digest : BitVec 64 := 0x1540#64
abbrev SG_PC_wed_extract : BitVec 64 := 0x15c4#64
abbrev SG_PC_wed_lo_loop : BitVec 64 := 0x15e0#64
abbrev SG_PC_wed_hi_loop : BitVec 64 := 0x1600#64
abbrev SG_PC_wed_fail : BitVec 64 := 0x163c#64
abbrev SG_PC_muladd_u32 : BitVec 64 := 0x1648#64
abbrev SG_PC_muladd_loop : BitVec 64 := 0x165c#64
abbrev SG_PC_bit_put : BitVec 64 := 0x1684#64
abbrev SG_PC_store_le_bytes : BitVec 64 := 0x16dc#64
abbrev SG_PC_store_le_loop : BitVec 64 := 0x16e0#64
abbrev SG_PC_pack_sig : BitVec 64 := 0x16f8#64
abbrev SG_PC_ps_mid_zero : BitVec 64 := 0x1724#64
abbrev SG_PC_ps_chain_loop : BitVec 64 := 0x1744#64
abbrev SG_PC_ps_merkle_loop : BitVec 64 := 0x1790#64
abbrev SG_PC_ps_chk15 : BitVec 64 := 0x17a4#64
abbrev SG_PC_ps_chk25 : BitVec 64 := 0x17b4#64
abbrev SG_PC_ps_chk34 : BitVec 64 := 0x17c4#64
abbrev SG_PC_ps_m_uncarried : BitVec 64 := 0x17d4#64
abbrev SG_PC_ps_m_carried : BitVec 64 := 0x1810#64
abbrev SG_PC_ps_m_next : BitVec 64 := 0x1874#64
abbrev SG_PC_ps_mid_copy : BitVec 64 := 0x1898#64
abbrev SG_PC_ps_tail_zero : BitVec 64 := 0x1978#64
abbrev SG_PC_ps_q10_pack : BitVec 64 := 0x1998#64
abbrev SG_PC_ps_q13_grp : BitVec 64 := 0x19bc#64
abbrev SG_PC_ps_q13_pack : BitVec 64 := 0x19dc#64
abbrev SG_PC_ps_tail_store : BitVec 64 := 0x1a1c#64
abbrev SG_PC_bgs_build_owner : BitVec 64 := 0x1a60#64
abbrev SG_PC_bo_chk5 : BitVec 64 := 0x1acc#64
abbrev SG_PC_bo_chk11 : BitVec 64 := 0x1ae4#64
abbrev SG_PC_bo_gl : BitVec 64 := 0x1b00#64
abbrev SG_PC_bo_meta_done : BitVec 64 := 0x1b10#64
abbrev SG_PC_bo_lf_loop : BitVec 64 := 0x1b3c#64
abbrev SG_PC_bo_guard_full : BitVec 64 := 0x1c6c#64
abbrev SG_PC_bo_no_guard : BitVec 64 := 0x1c78#64
abbrev SG_PC_bo_guard_done : BitVec 64 := 0x1c84#64
abbrev SG_PC_bo_child_zero : BitVec 64 := 0x1cbc#64
abbrev SG_PC_bo_leaf_hash : BitVec 64 := 0x1cc8#64
abbrev SG_PC_bo_stack_loop : BitVec 64 := 0x1cfc#64
abbrev SG_PC_bo_edge_full : BitVec 64 := 0x1df8#64
abbrev SG_PC_bo_edge_done : BitVec 64 := 0x1e00#64
abbrev SG_PC_bo_stack_merge : BitVec 64 := 0x1e34#64
abbrev SG_PC_bo_lf_next : BitVec 64 := 0x1ea4#64
abbrev SG_PC_bgs_sign : BitVec 64 := 0x1ef8#64
abbrev SG_PC_bs_round_loop : BitVec 64 := 0x1f28#64
abbrev SG_PC_bs_not_r0 : BitVec 64 := 0x1f34#64
abbrev SG_PC_bs_ow_loop : BitVec 64 := 0x1f4c#64
abbrev SG_PC_bs_top5_loop : BitVec 64 := 0x1fd4#64
abbrev SG_PC_bs_top_lvl : BitVec 64 := 0x2030#64
abbrev SG_PC_bs_top_pair : BitVec 64 := 0x2078#64
abbrev SG_PC_bs_top_done : BitVec 64 := 0x20f0#64
abbrev SG_PC_wots_leaf_sign : BitVec 64 := 0x2140#64
abbrev SG_PC_wl_wbuf_zero : BitVec 64 := 0x21a8#64
abbrev SG_PC_wl_loop : BitVec 64 := 0x21dc#64
abbrev SG_PC_wl_no_tap : BitVec 64 := 0x22bc#64
abbrev SG_PC_wl_store_end : BitVec 64 := 0x22d4#64
abbrev SG_PC_ht_sign : BitVec 64 := 0x2364#64
abbrev SG_PC_hs_layer_loop : BitVec 64 := 0x23a0#64
abbrev SG_PC_hs_grind_loop : BitVec 64 := 0x2460#64
abbrev SG_PC_hs_grind_ok : BitVec 64 := 0x24a8#64
abbrev SG_PC_hs_tree_loop : BitVec 64 := 0x24c4#64
abbrev SG_PC_hs_compute_leaf : BitVec 64 := 0x24e0#64
abbrev SG_PC_hs_have_leaf : BitVec 64 := 0x2504#64
abbrev SG_PC_hs_stack_loop : BitVec 64 := 0x250c#64
abbrev SG_PC_hs_auth_store : BitVec 64 := 0x2540#64
abbrev SG_PC_hs_no_auth_tap : BitVec 64 := 0x254c#64
abbrev SG_PC_hs_stack_merge : BitVec 64 := 0x2570#64
abbrev SG_PC_hs_root_ready : BitVec 64 := 0x25d4#64
abbrev SG_PC_hs_tree_next : BitVec 64 := 0x25fc#64
abbrev SG_PC_hs_exit : BitVec 64 := 0x2614#64
def SG_CODE_start : List (BitVec 32) := [
  0x650010ef#32, 0x00200313#32, 0x0062b023#32, 0x0002b423#32, 0x01003303#32, 0x01803383#32,
  0x0062b823#32, 0x0072bc23#32, 0x03003303#32, 0x0262b023#32, 0x03803303#32, 0x0262b423#32,
  0x04003303#32, 0x0262b823#32, 0x04803303#32, 0x0262bc23#32, 0x00000293#32, 0x00001537#32,
  0x04000593#32, 0x04050613#32, 0x00000073#32, 0x000012b7#32, 0x0402b403#32, 0x0482b483#32,
  0x0502b903#32, 0x00197913#32, 0x000012b7#32, 0x00891313#32, 0x00336313#32, 0x0062b023#32,
  0x0002b423#32, 0x0092bc23#32, 0x00000993#32, 0x02000a37#32, 0x01344333#32, 0x000012b7#32,
  0x0062b823#32, 0x00000293#32, 0x00001537#32, 0x04000593#32, 0x06050613#32, 0x00000073#32,
  0x670010ef#32, 0x00051863#32, 0x00198993#32, 0xfd49eae3#32, 0x0380006f#32, 0x01344333#32,
  0x000012b7#32, 0x0a62b023#32, 0x0a92b423#32, 0x0b22b823#32, 0x294000ef#32, 0x625000ef#32,
  0x28c010ef#32, 0x00051a63#32, 0x618000ef#32, 0x00100293#32, 0x00000513#32, 0x00000073#32,
  0x00100293#32, 0x00100513#32, 0x00000073#32
]
theorem codeAt_SG_start : CodeAt signImage 0x1000#64 SG_CODE_start := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 0).take 63 = SG_CODE_start := by decide +kernel
  exact h ▸ List.take_prefix 63 (signImage.code.drop 0)
theorem codeAt_SG_hout_nodec : CodeAt signImage 0x10fc#64 CODE_hout_nodec := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 63).take 14 = CODE_hout_nodec := by decide +kernel
  exact h ▸ List.take_prefix 14 (signImage.code.drop 63)
theorem codeAt_SG_hout_nodem : CodeAt signImage 0x1134#64 CODE_hout_nodem := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 77).take 14 = CODE_hout_nodem := by decide +kernel
  exact h ▸ List.take_prefix 14 (signImage.code.drop 77)
def CODE_hash_merge_c : List (BitVec 32) := [
  0x00001337#32, 0x00a33023#32, 0x00b33423#32, 0x00c33823#32, 0x00d33c23#32, 0x02f33023#32, 0x03033423#32, 0x02e33823#32,
  0x03133c23#32, 0x00000293#32, 0x00030513#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0x00008067#32
]
theorem codeAt_SG_hash_merge_c : CodeAt signImage 0x116c#64 CODE_hash_merge_c := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 91).take 16 = CODE_hash_merge_c := by decide +kernel
  exact h ▸ List.take_prefix 16 (signImage.code.drop 91)
theorem codeAt_SG_hash_merge_m : CodeAt signImage 0x11ac#64 CODE_hash_merge_m := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 107).take 20 = CODE_hash_merge_m := by decide +kernel
  exact h ▸ List.take_prefix 20 (signImage.code.drop 107)
theorem codeAt_SG_run_chain_c : CodeAt signImage 0x11fc#64 CODE_run_chain_c := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 127).take 39 = CODE_run_chain_c := by decide +kernel
  exact h ▸ List.take_prefix 39 (signImage.code.drop 127)
def CODE_unrank_shape : List (BitVec 32) := [
  0x010002b7#32, 0xed028293#32, 0x00351313#32, 0x006282b3#32, 0x0052c683#32, 0x0062c703#32, 0x0072c303#32, 0x00431313#32,
  0x010007b7#32, 0xef078793#32, 0x006787b3#32, 0x00000813#32, 0x01028333#32, 0x00034383#32, 0x00e3e463#32, 0x00070393#32,
  0x00000e13#32, 0x02038063#32, 0x41c70eb3#32, 0x01d78eb3#32, 0x000ecf03#32, 0x01e5e863#32, 0x41e585b3#32, 0x001e0e13#32,
  0xfe7e64e3#32, 0x00381e93#32, 0x01d60eb3#32, 0x01ceb023#32, 0x41c70733#32, 0x01078793#32, 0x00180813#32, 0xfad86ae3#32,
  0x00008067#32
]
theorem codeAt_SG_unrank_shape : CodeAt signImage 0x1298#64 CODE_unrank_shape := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 166).take 33 = CODE_unrank_shape := by decide +kernel
  exact h ▸ List.take_prefix 33 (signImage.code.drop 166)
def CODE_check_hmsg : List (BitVec 32) := [
  0x000012b7#32, 0x06028293#32, 0x01000337#32, 0xeb030313#32, 0x0002b383#32, 0x0253d393#32, 0x77f00e13#32, 0x03c3f263#32,
  0x0102b383#32, 0x00033e03#32, 0x01c3fc63#32, 0x0182b383#32, 0x01033e03#32, 0x01c3f663#32, 0x00100513#32, 0x00008067#32,
  0x00000513#32, 0x00008067#32
]
theorem codeAt_SG_check_hmsg : CodeAt signImage 0x131c#64 CODE_check_hmsg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 199).take 18 = CODE_check_hmsg := by decide +kernel
  exact h ▸ List.take_prefix 18 (signImage.code.drop 199)
def CODE_decode_hmsg : List (BitVec 32) := [
  0xfc010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x000012b7#32,
  0x06028293#32, 0x0002b303#32, 0x01b31313#32, 0x01b35313#32, 0x000013b7#32, 0x10038393#32, 0x0063b023#32, 0x0082b303#32,
  0x02f35e13#32, 0x03fe7e13#32, 0x01c3b423#32, 0x00001eb7#32, 0x110e8e93#32, 0x00001f37#32, 0x170f0f13#32, 0x01cf3023#32,
  0x00000f93#32, 0x00b00513#32, 0x00f37593#32, 0x003f9613#32, 0x00ce86b3#32, 0x00b6b023#32, 0x00fe7e13#32, 0x004e1e13#32,
  0x00be6e33#32, 0x00cf06b3#32, 0x01c6b423#32, 0x00435313#32, 0x001f8f93#32, 0xfcafeae3#32, 0x00737593#32, 0x04bebc23#32,
  0x01000337#32, 0xeb030313#32, 0x0102b403#32, 0x00833383#32, 0x02747433#32, 0x10600393#32, 0x027475b3#32, 0x02745433#32,
  0x00000513#32, 0x00001637#32, 0x20060613#32, 0xe69ff0ef#32, 0x00100493#32, 0x00500913#32, 0x09100393#32, 0x027475b3#32,
  0x02745433#32, 0x00100513#32, 0x00649613#32, 0x00001e37#32, 0x200e0e13#32, 0x01c60633#32, 0xe3dff0ef#32, 0x00148493#32,
  0xfd24ece3#32, 0x00600493#32, 0x00800913#32, 0x09100393#32, 0x027475b3#32, 0x02745433#32, 0x00100513#32, 0x00649613#32,
  0x00001e37#32, 0x200e0e13#32, 0x01c60633#32, 0xe09ff0ef#32, 0x00148493#32, 0xfd24ece3#32, 0x000012b7#32, 0x06028293#32,
  0x01000337#32, 0xeb030313#32, 0x0182b403#32, 0x01833383#32, 0x02747433#32, 0x00800493#32, 0x00b00913#32, 0x09100393#32,
  0x027475b3#32, 0x02745433#32, 0x00100513#32, 0x00649613#32, 0x00001e37#32, 0x200e0e13#32, 0x01c60633#32, 0xdb9ff0ef#32,
  0x00148493#32, 0xfd24ece3#32, 0x3eb00393#32, 0x027475b3#32, 0x02745433#32, 0x00200513#32, 0x00001637#32, 0x34060613#32,
  0xd95ff0ef#32, 0x1af00393#32, 0x027475b3#32, 0x00300513#32, 0x00001637#32, 0x4c060613#32, 0xd7dff0ef#32, 0x00013083#32,
  0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x04010113#32, 0x00008067#32
]
theorem codeAt_SG_decode_hmsg : CodeAt signImage 0x1364#64 CODE_decode_hmsg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 217).take 119 = CODE_decode_hmsg := by decide +kernel
  exact h ▸ List.take_prefix 119 (signImage.code.drop 217)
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
theorem codeAt_SG_wots_eval_digest : CodeAt signImage 0x1540#64 CODE_wots_eval_digest := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 336).take 66 = CODE_wots_eval_digest := by decide +kernel
  exact h ▸ List.take_prefix 66 (signImage.code.drop 336)
def SG_CODE_muladd_u32 : List (BitVec 32) := [
  0x000022b7#32, 0x90028293#32, 0x00002337#32, 0x9a030313#32, 0x00058393#32, 0x0002be03#32,
  0x02ae0eb3#32, 0x007e8eb3#32, 0x020e9f13#32, 0x020f5f13#32, 0x020ed393#32, 0x01e2b023#32,
  0x00828293#32, 0xfe62e0e3#32, 0x00008067#32
]
theorem codeAt_SG_muladd_u32 : CodeAt signImage 0x1648#64 SG_CODE_muladd_u32 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 402).take 15 = SG_CODE_muladd_u32 := by decide +kernel
  exact h ▸ List.take_prefix 15 (signImage.code.drop 402)
def SG_CODE_bit_put : List (BitVec 32) := [
  0x00355293#32, 0x00757313#32, 0x000023b7#32, 0x80038393#32, 0x005383b3#32, 0x00659e33#32,
  0x0003ce83#32, 0x01ceeeb3#32, 0x01d38023#32, 0x008e5e13#32, 0x0013ce83#32, 0x01ceeeb3#32,
  0x01d380a3#32, 0x008e5e13#32, 0x0023ce83#32, 0x01ceeeb3#32, 0x01d38123#32, 0x008e5e13#32,
  0x0033ce83#32, 0x01ceeeb3#32, 0x01d381a3#32, 0x00008067#32
]
theorem codeAt_SG_bit_put : CodeAt signImage 0x1684#64 SG_CODE_bit_put := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 417).take 22 = SG_CODE_bit_put := by decide +kernel
  exact h ▸ List.take_prefix 22 (signImage.code.drop 417)
def SG_CODE_store_le_bytes : List (BitVec 32) := [
  0x00000293#32, 0x00550333#32, 0x00b30023#32, 0x0085d593#32, 0x00128293#32, 0xfec2e8e3#32,
  0x00008067#32
]
theorem codeAt_SG_store_le_bytes : CodeAt signImage 0x16dc#64 SG_CODE_store_le_bytes := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 439).take 7 = SG_CODE_store_le_bytes := by decide +kernel
  exact h ▸ List.take_prefix 7 (signImage.code.drop 439)
def SG_CODE_pack_sig : List (BitVec 32) := [
  0xfc010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32,
  0x03413423#32, 0x03513823#32, 0x00002337#32, 0x80030293#32, 0x8c030313#32, 0x0002b023#32,
  0x00828293#32, 0xfe62ece3#32, 0x05000413#32, 0x000024b7#32, 0x00000913#32, 0x08700993#32,
  0x00000a13#32, 0x00040513#32, 0x0004b583#32, 0x00800613#32, 0xf8dff0ef#32, 0x00840513#32,
  0x0084ba83#32, 0x000a8593#32, 0x00700613#32, 0xf79ff0ef#32, 0x000a0513#32, 0x038ad593#32,
  0xf15ff0ef#32, 0x00f40413#32, 0x02048493#32, 0x006a0a13#32, 0x00190913#32, 0xfd3960e3#32,
  0x00000913#32, 0x02a00993#32, 0x00500293#32, 0x00d00a93#32, 0x06590c63#32, 0x00f00293#32,
  0x00d00a93#32, 0x06590663#32, 0x01900293#32, 0x00c00a93#32, 0x06590063#32, 0x02200293#32,
  0x00b00a93#32, 0x04590a63#32, 0x02900293#32, 0x01000a93#32, 0x04590463#32, 0x00000a93#32,
  0x00000013#32, 0x00040513#32, 0x0004b583#32, 0x00800613#32, 0xefdff0ef#32, 0x00840513#32,
  0x0084ba83#32, 0x000a8593#32, 0x00600613#32, 0xee9ff0ef#32, 0x000a0513#32, 0x030ad593#32,
  0xe85ff0ef#32, 0x00e40413#32, 0x00da0a13#32, 0x0680006f#32, 0x0004b303#32, 0x0084b383#32,
  0x04000e13#32, 0x415e0e33#32, 0x01535eb3#32, 0x01c39f33#32, 0x01eeeeb3#32, 0x0153dfb3#32,
  0x03f13c23#32, 0x00040513#32, 0x000e8593#32, 0x00800613#32, 0xe9dff0ef#32, 0x00840513#32,
  0x03813583#32, 0x00400613#32, 0xe8dff0ef#32, 0x000a0513#32, 0x03813583#32, 0x0205d593#32,
  0xe25ff0ef#32, 0x00c40413#32, 0x01d00293#32, 0x415282b3#32, 0x005a0a33#32, 0x02048493#32,
  0x00190913#32, 0xf1396ae3#32, 0x000022b7#32, 0x80028293#32, 0x00001337#32, 0xa7b30313#32,
  0x00000393#32, 0x0ab00e13#32, 0x00728eb3#32, 0x000ecf03#32, 0x00730eb3#32, 0x01ee8023#32,
  0x00138393#32, 0xffc3e6e3#32, 0x0ab2c283#32, 0x00001337#32, 0x0a033383#32, 0x0a833e03#32,
  0x0b033e83#32, 0x00001337#32, 0x0c033503#32, 0x0c833583#32, 0x0d033603#32, 0x0d833683#32,
  0x01465a13#32, 0x02c61613#32, 0x02c65613#32, 0x00339f13#32, 0x005f6f33#32, 0x03d3df93#32,
  0x003e1713#32, 0x00efefb3#32, 0x03de5713#32, 0x003e9793#32, 0x00f76733#32, 0x00451793#32,
  0x00f76733#32, 0x01b59793#32, 0x00f76733#32, 0x03261793#32, 0x00f76733#32, 0x00e65793#32,
  0x00669813#32, 0x0107e7b3#32, 0x000022b7#32, 0x020f1313#32, 0x02035313#32, 0x9062b023#32,
  0x020f5313#32, 0x9062b423#32, 0x020f9313#32, 0x02035313#32, 0x9062b823#32, 0x020fd313#32,
  0x9062bc23#32, 0x02071313#32, 0x02035313#32, 0x9262b023#32, 0x02075313#32, 0x9262b423#32,
  0x92f2b823#32, 0x93828313#32, 0x000023b7#32, 0x9a038393#32, 0x00033023#32, 0x00830313#32,
  0xfe736ce3#32, 0x000a0593#32, 0x00003337#32, 0x60030293#32, 0x52030313#32, 0x00500393#32,
  0x027585b3#32, 0x0102be03#32, 0x01c585b3#32, 0xfe028293#32, 0xfe62f8e3#32, 0x001dd537#32,
  0xd6550513#32, 0xc95ff0ef#32, 0x00c00413#32, 0x00d00293#32, 0x02540333#32, 0x00531393#32,
  0x00002e37#32, 0x007e0333#32, 0x18030293#32, 0x00000593#32, 0x00500393#32, 0x027585b3#32,
  0x0102be03#32, 0x01c585b3#32, 0xfe028293#32, 0xfe62f8e3#32, 0x48c27537#32, 0x39550513#32,
  0xc51ff0ef#32, 0xfff40413#32, 0xfa045ee3#32, 0x00001437#32, 0xb2640413#32, 0x000024b7#32,
  0x90048493#32, 0x00000913#32, 0x01400993#32, 0x00040513#32, 0x0004b583#32, 0x00400613#32,
  0xcb5ff0ef#32, 0x00440413#32, 0x00848493#32, 0x00190913#32, 0xff3962e3#32, 0x00013083#32,
  0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32,
  0x04010113#32, 0x00008067#32
]
theorem codeAt_SG_pack_sig : CodeAt signImage 0x16f8#64 SG_CODE_pack_sig := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 446).take 218 = SG_CODE_pack_sig := by decide +kernel
  exact h ▸ List.take_prefix 218 (signImage.code.drop 446)
def SG_CODE_bgs_build_owner : List (BitVec 32) := [
  0xf7010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32,
  0x03413423#32, 0x03513823#32, 0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32,
  0x05a13c23#32, 0x07b13023#32, 0x00050413#32, 0x00058493#32, 0x00060913#32, 0x00068993#32,
  0x000012b7#32, 0x1002ba03#32, 0x00400a93#32, 0x00100b13#32, 0x00000293#32, 0x00041863#32,
  0x00000b13#32, 0x00000313#32, 0x0480006f#32, 0x00500393#32, 0x00741a63#32, 0x00200b13#32,
  0x00100293#32, 0x01500313#32, 0x0300006f#32, 0x00b00393#32, 0x00741c63#32, 0x00300a93#32,
  0x00300b13#32, 0x00100293#32, 0x02e00313#32, 0x0140006f#32, 0x00241313#32, 0x00500393#32,
  0x00746463#32, 0x00130313#32, 0x06513423#32, 0x06613823#32, 0x00341393#32, 0x00001e37#32,
  0x007e0e33#32, 0x110e3e03#32, 0x07c13c23#32, 0x00100393#32, 0x015393b3#32, 0x08713023#32,
  0x00000b93#32, 0x06813283#32, 0x12028c63#32, 0x000012b7#32, 0x00841313#32, 0x00136313#32,
  0x00c49393#32, 0x00736333#32, 0x014b9393#32, 0x00736333#32, 0x0062b023#32, 0x0142b423#32,
  0x00003303#32, 0x00803383#32, 0x0062b823#32, 0x0072bc23#32, 0x0202b023#32, 0x0202b423#32,
  0x0202b823#32, 0x0202bc23#32, 0x00000293#32, 0x00001537#32, 0x04000593#32, 0x04050613#32,
  0x00000073#32, 0xd60ff0ef#32, 0x010002b7#32, 0x003b1313#32, 0x006282b3#32, 0x015282b3#32,
  0xed02c383#32, 0x00841693#32, 0x0046e693#32, 0x00c49293#32, 0x0056e6b3#32, 0x014b9293#32,
  0x0056e6b3#32, 0x000a0713#32, 0x01800793#32, 0x00000813#32, 0x08098a63#32, 0x07813283#32,
  0x085b9663#32, 0x00641293#32, 0x003a9313#32, 0x006282b3#32, 0x00001337#32, 0x006282b3#32,
  0x2002be03#32, 0x41c388b3#32, 0x08d13423#32, 0xdf8ff0ef#32, 0x07013283#32, 0xfff28293#32,
  0x00529293#32, 0x00002337#32, 0x00530333#32, 0x00a33023#32, 0x00b33423#32, 0x00c33823#32,
  0x010002b7#32, 0x003b1313#32, 0x006282b3#32, 0x015282b3#32, 0xed02c383#32, 0x00641293#32,
  0x003a9313#32, 0x006282b3#32, 0x00001337#32, 0x006282b3#32, 0x2002b883#32, 0x41138833#32,
  0x08813683#32, 0x000a0713#32, 0x01800793#32, 0xd98ff0ef#32, 0x01c0006f#32, 0x00038893#32,
  0xd8cff0ef#32, 0x0100006f#32, 0x00000513#32, 0x00000593#32, 0x00000613#32, 0x00060713#32,
  0x00058693#32, 0x00050613#32, 0x00b00293#32, 0x02540463#32, 0x00f4f293#32, 0x00429293#32,
  0x017282b3#32, 0x00529293#32, 0x005902b3#32, 0x0002b783#32, 0x0082b803#32, 0x0102b883#32,
  0x0100006f#32, 0x00000793#32, 0x00000813#32, 0x00000893#32, 0x00841513#32, 0x00856513#32,
  0x00c49293#32, 0x00556533#32, 0x014b9293#32, 0x00556533#32, 0x000a0593#32, 0xc88ff0ef#32,
  0xc14ff0ef#32, 0x00050c13#32, 0x00058c93#32, 0x00060d13#32, 0x00000d93#32, 0xfffa8f13#32,
  0x41bf0f33#32, 0x01bbdfb3#32, 0x010002b7#32, 0x003b1313#32, 0x006282b3#32, 0x01e282b3#32,
  0xed02c383#32, 0x00841693#32, 0x00c6e693#32, 0x00c49293#32, 0x0056e6b3#32, 0x014f1293#32,
  0x0056e6b3#32, 0x017f9293#32, 0x0056e6b3#32, 0x000c0513#32, 0x000c8593#32, 0x000d0613#32,
  0x000a0713#32, 0x01c00793#32, 0x00000813#32, 0x0a098263#32, 0x07813283#32, 0x01b2d2b3#32,
  0x0012c293#32, 0x085f9a63#32, 0x00641293#32, 0x003f1313#32, 0x006282b3#32, 0x00001337#32,
  0x006282b3#32, 0x2002be03#32, 0x41c388b3#32, 0x08d13423#32, 0xc74ff0ef#32, 0xfffa8f13#32,
  0x41bf0f33#32, 0x07013283#32, 0x01e282b3#32, 0x00529293#32, 0x00002337#32, 0x00530333#32,
  0x00a33023#32, 0x00b33423#32, 0x00c33823#32, 0x010002b7#32, 0x003b1313#32, 0x006282b3#32,
  0x01e282b3#32, 0xed02c383#32, 0x00641293#32, 0x003f1313#32, 0x006282b3#32, 0x00001337#32,
  0x006282b3#32, 0x2002b883#32, 0x41138833#32, 0x08813683#32, 0x000a0713#32, 0x01c00793#32,
  0xc0cff0ef#32, 0x00c0006f#32, 0x00038893#32, 0xc00ff0ef#32, 0x00050c13#32, 0x00058c93#32,
  0x00060d13#32, 0x01bbdfb3#32, 0x001ff293#32, 0x02029063#32, 0x005d9293#32, 0x00002337#32,
  0x00530333#32, 0xd1833023#32, 0xd1933423#32, 0xd1a33823#32, 0x0740006f#32, 0x005d9293#32,
  0x00002337#32, 0x00530333#32, 0xd0033603#32, 0xd0833683#32, 0xd1033703#32, 0x000c0793#32,
  0x000c8813#32, 0x000d0893#32, 0xfffa8f13#32, 0x41bf0f33#32, 0x001fdf93#32, 0x00841513#32,
  0x01056513#32, 0x00c49293#32, 0x00556533#32, 0x014f1293#32, 0x00556533#32, 0x017f9293#32,
  0x00556533#32, 0x000a0593#32, 0xae4ff0ef#32, 0xa70ff0ef#32, 0x00050c13#32, 0x00058c93#32,
  0x00060d13#32, 0x001d8d93#32, 0xe55deee3#32, 0x001b8b93#32, 0x08013283#32, 0xc85be8e3#32,
  0x000c0513#32, 0x000c8593#32, 0x000d0613#32, 0x00013083#32, 0x00813403#32, 0x01013483#32,
  0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32,
  0x04813c03#32, 0x05013c83#32, 0x05813d03#32, 0x06013d83#32, 0x09010113#32, 0x00008067#32
]
theorem codeAt_SG_bgs_build_owner : CodeAt signImage 0x1a60#64 SG_CODE_bgs_build_owner := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 664).take 294 = SG_CODE_bgs_build_owner := by decide +kernel
  exact h ▸ List.take_prefix 294 (signImage.code.drop 664)
def SG_CODE_bgs_sign : List (BitVec 32) := [
  0xfb010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32,
  0x03413423#32, 0x03513823#32, 0x03613c23#32, 0x00b00413#32, 0x000044b7#32, 0x00006937#32,
  0x10000a13#32, 0x00041463#32, 0x04000a13#32, 0x00341293#32, 0x00001337#32, 0x17030313#32,
  0x00530333#32, 0x00033a83#32, 0x00000993#32, 0x00040513#32, 0x00098593#32, 0x00090613#32,
  0x415986b3#32, 0x0016b693#32, 0xb01ff0ef#32, 0x00599293#32, 0x005482b3#32, 0x00a2b023#32,
  0x00b2b423#32, 0x00c2b823#32, 0x00198993#32, 0xfd49e8e3#32, 0x00048293#32, 0x00090493#32,
  0x00028913#32, 0xfff40413#32, 0xf8045ce3#32, 0x000012b7#32, 0x1002bb03#32, 0x000012b7#32,
  0x1082ba83#32, 0x001ac293#32, 0x00529293#32, 0x005902b3#32, 0x00003337#32, 0x0002b383#32,
  0x0c733023#32, 0x0082b383#32, 0x0c733423#32, 0x0102b383#32, 0x0c733823#32, 0x00000993#32,
  0x02000a13#32, 0x00699293#32, 0x005902b3#32, 0x0002b603#32, 0x0082b683#32, 0x0102b703#32,
  0x0202b783#32, 0x0282b803#32, 0x0302b883#32, 0x00c99513#32, 0x51456513#32, 0x000b0593#32,
  0x96cff0ef#32, 0x930ff0ef#32, 0x00599293#32, 0x00008337#32, 0x00530333#32, 0x00a33023#32,
  0x00b33423#32, 0x00c33823#32, 0x00198993#32, 0xfb49e8e3#32, 0x00000413#32, 0x02000a13#32,
  0x00140293#32, 0x005ad333#32, 0x00134313#32, 0x00531313#32, 0x000083b7#32, 0x00638333#32,
  0x08740393#32, 0x00539393#32, 0x00002e37#32, 0x007e03b3#32, 0x00033e03#32, 0x01c3b023#32,
  0x00833e03#32, 0x01c3b423#32, 0x01033e03#32, 0x01c3b823#32, 0x001a5a13#32, 0x00000993#32,
  0x00699293#32, 0x00008337#32, 0x005302b3#32, 0x0002b603#32, 0x0082b683#32, 0x0102b703#32,
  0x0202b783#32, 0x0282b803#32, 0x0302b883#32, 0x00400293#32, 0x408282b3#32, 0x00829513#32,
  0x01456513#32, 0x00c99313#32, 0x00656533#32, 0x000b0593#32, 0x8f4ff0ef#32, 0x00400293#32,
  0x02540863#32, 0x870ff0ef#32, 0x00599293#32, 0x00008337#32, 0x00530333#32, 0x00a33023#32,
  0x00b33423#32, 0x00c33823#32, 0x00198993#32, 0xf949eae3#32, 0x00140413#32, 0xf45ff06f#32,
  0x00001337#32, 0x04030293#32, 0x0002b383#32, 0x08733023#32, 0x0082b383#32, 0x08733423#32,
  0x0102b383#32, 0x08733823#32, 0x0182b383#32, 0x08733c23#32, 0x00013083#32, 0x00813403#32,
  0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32,
  0x05010113#32, 0x00008067#32
]
theorem codeAt_SG_bgs_sign : CodeAt signImage 0x1ef8#64 SG_CODE_bgs_sign := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 958).take 146 = SG_CODE_bgs_sign := by decide +kernel
  exact h ▸ List.take_prefix 146 (signImage.code.drop 958)
def SG_CODE_wots_leaf_sign : List (BitVec 32) := [
  0xf9010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32,
  0x03413423#32, 0x03513823#32, 0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32,
  0x00050413#32, 0x00058493#32, 0x00060913#32, 0x00068993#32, 0x010002b7#32, 0x00741313#32,
  0x006282b3#32, 0xcc02ba03#32, 0xcc82ba83#32, 0xfffa8a93#32, 0xd202bb03#32, 0x00001337#32,
  0x60030293#32, 0x78030313#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x00841293#32,
  0x01c2e293#32, 0x00c49313#32, 0x0062e2b3#32, 0x01891313#32, 0x0062e2b3#32, 0x00001337#32,
  0x60533023#32, 0x00000c13#32, 0x00000b93#32, 0x000012b7#32, 0x00841313#32, 0x00536313#32,
  0x00c49393#32, 0x00736333#32, 0x018b9393#32, 0x00736333#32, 0x0062b023#32, 0x0122b423#32,
  0x00003303#32, 0x00803383#32, 0x0062b823#32, 0x0072bc23#32, 0x0202b023#32, 0x0202b423#32,
  0x0202b823#32, 0x0202bc23#32, 0x00000293#32, 0x00001537#32, 0x04000593#32, 0x04050613#32,
  0x00000073#32, 0xec9fe0ef#32, 0x00841c93#32, 0x018cec93#32, 0x00c49293#32, 0x005cecb3#32,
  0x018b9293#32, 0x005cecb3#32, 0x06098663#32, 0x003b9293#32, 0x00001337#32, 0x00530333#32,
  0x50033883#32, 0x000c8693#32, 0x00090713#32, 0x02000793#32, 0x00000813#32, 0xf89fe0ef#32,
  0x017b02b3#32, 0x00529293#32, 0x00002337#32, 0x00530333#32, 0x00a33023#32, 0x00b33423#32,
  0x00c33823#32, 0x003b9293#32, 0x00001337#32, 0x00530333#32, 0x50033803#32, 0x410a88b3#32,
  0x000c8693#32, 0x00090713#32, 0x02000793#32, 0xf49fe0ef#32, 0x01c0006f#32, 0x000c8693#32,
  0x00090713#32, 0x02000793#32, 0x00000813#32, 0x000a8893#32, 0xf2dfe0ef#32, 0x004b9293#32,
  0x00001337#32, 0x60830313#32, 0x00530333#32, 0x00a33023#32, 0x00367393#32, 0x03e39393#32,
  0x0075e3b3#32, 0x00733423#32, 0x00265393#32, 0x017393b3#32, 0x007c6c33#32, 0x001b8b93#32,
  0xed4beae3#32, 0x000012b7#32, 0x7782bc23#32, 0x00000293#32, 0x00001637#32, 0x60060513#32,
  0x18000593#32, 0x04060613#32, 0x00000073#32, 0xe09fe0ef#32, 0x00013083#32, 0x00813403#32,
  0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32,
  0x04013b83#32, 0x04813c03#32, 0x05013c83#32, 0x07010113#32, 0x00008067#32
]
theorem codeAt_SG_wots_leaf_sign : CodeAt signImage 0x2140#64 SG_CODE_wots_leaf_sign := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1104).take 137 = SG_CODE_wots_leaf_sign := by decide +kernel
  exact h ▸ List.take_prefix 137 (signImage.code.drop 1104)
def SG_CODE_ht_sign : List (BitVec 32) := [
  0xf8010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32,
  0x03413423#32, 0x03513823#32, 0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32,
  0x05a13c23#32, 0x07b13023#32, 0x00000413#32, 0x010004b7#32, 0xcb048493#32, 0x00741293#32,
  0x005484b3#32, 0x0004bd83#32, 0x0604b283#32, 0x00001337#32, 0x10033383#32, 0x0053de33#32,
  0x00100e93#32, 0x01be9eb3#32, 0xfffe8e93#32, 0x01de7933#32, 0x01b282b3#32, 0x0053d9b3#32,
  0x00040513#32, 0x00194593#32, 0x00098613#32, 0x00000693#32, 0xd55ff0ef#32, 0x000022b7#32,
  0xa0a2b023#32, 0xa0b2b423#32, 0xa0c2b823#32, 0x0584b303#32, 0x00100393#32, 0x006393b3#32,
  0xfff38393#32, 0x00757b33#32, 0x000012b7#32, 0x0132b423#32, 0x00001337#32, 0x08033383#32,
  0x0072b823#32, 0x08833383#32, 0x0072bc23#32, 0x09033383#32, 0x0272b023#32, 0x09833383#32,
  0x0272b423#32, 0x0202b823#32, 0x0202bc23#32, 0x00841b93#32, 0x024beb93#32, 0x00c91293#32,
  0x005bebb3#32, 0x00000a13#32, 0x0684ba83#32, 0x000012b7#32, 0x018a1313#32, 0x006be333#32,
  0x0062b023#32, 0x00000293#32, 0x00001537#32, 0x04000593#32, 0x04050613#32, 0x00000073#32,
  0x00040513#32, 0x00100593#32, 0x000b0613#32, 0x8b0ff0ef#32, 0x00051a63#32, 0x001a0a13#32,
  0xfd5a62e3#32, 0x00100513#32, 0x1700006f#32, 0x00341293#32, 0x00001337#32, 0x0c030313#32,
  0x00530333#32, 0x01433023#32, 0x00000a13#32, 0x0084ba83#32, 0x00194293#32, 0x005a1c63#32,
  0x000022b7#32, 0xa002bb03#32, 0xa082bb83#32, 0xa102bc03#32, 0x0280006f#32, 0x00040513#32,
  0x000a0593#32, 0x00098613#32, 0x412a06b3#32, 0x0016b693#32, 0xc4dff0ef#32, 0x00050b13#32,
  0x00058b93#32, 0x00060c13#32, 0x00000c93#32, 0x000a0d13#32, 0x019952b3#32, 0x0012c293#32,
  0x025d1c63#32, 0x0784b303#32, 0x01930333#32, 0x00531313#32, 0x000023b7#32, 0x00730333#32,
  0x000b0e13#32, 0x000c9863#32, 0x0584be83#32, 0x01de5e33#32, 0x01de1e33#32, 0x01c33023#32,
  0x01733423#32, 0x01833823#32, 0x001d7293#32, 0x02029063#32, 0x005c9293#32, 0x00002337#32,
  0x00530333#32, 0xb1633023#32, 0xb1733423#32, 0xb1833823#32, 0x0900006f#32, 0x005c9293#32,
  0x00002337#32, 0x00530333#32, 0xb0033603#32, 0xb0833683#32, 0xb1033703#32, 0x000b0793#32,
  0x000b8813#32, 0x000c0893#32, 0x001d5d13#32, 0x001c8c93#32, 0x00841513#32, 0x02056513#32,
  0x00cc9293#32, 0x00556533#32, 0x010d1293#32, 0x00556533#32, 0x00098593#32, 0xbf5fe0ef#32,
  0x01bc8c63#32, 0xb75fe0ef#32, 0x00050b13#32, 0x00058b93#32, 0x00060c13#32, 0xf3dff06f#32,
  0x000012b7#32, 0x00001337#32, 0x0402b383#32, 0x08733023#32, 0x0482b383#32, 0x08733423#32,
  0x0502b383#32, 0x08733823#32, 0x0582b383#32, 0x08733c23#32, 0x001a0a13#32, 0xed5a62e3#32,
  0x00140413#32, 0x00300293#32, 0xd8546ae3#32, 0x13c000ef#32, 0x00013083#32, 0x00813403#32,
  0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32,
  0x04013b83#32, 0x04813c03#32, 0x05013c83#32, 0x05813d03#32, 0x06013d83#32, 0x08010113#32,
  0x00008067#32
]
theorem codeAt_SG_ht_sign : CodeAt signImage 0x2364#64 SG_CODE_ht_sign := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1241).take 187 = SG_CODE_ht_sign := by decide +kernel
  exact h ▸ List.take_prefix 187 (signImage.code.drop 1241)

/-! ### gc-F5 sign stubs (appended at sign word 1473): `gc_tb` pre-walk top table, `gc_gx` gate hook, `gc_l3` layer 3 from the table -/
abbrev SG_PC_gc_tb : BitVec 64 := 0x2650#64
abbrev SG_PC_gc_gx : BitVec 64 := 0x2718#64
abbrev SG_PC_gc_l3 : BitVec 64 := 0x274c#64
def SG_CODE_gc_tb : List (BitVec 32) := [
  0xf8010113#32, 0x00000413#32, 0x000204b7#32, 0x00022937#32, 0x00300513#32, 0x00040593#32,
  0x00000613#32, 0x00000693#32, 0xad1ff0ef#32, 0x00541293#32, 0x012282b3#32, 0x00a2b023#32,
  0x00b2b423#32, 0x00c2b823#32, 0x00140413#32, 0x10000293#32, 0xfc5468e3#32, 0x08000993#32,
  0x00100a13#32, 0x00000a93#32, 0x01598b33#32, 0x006b1293#32, 0x009282b3#32, 0x0002b603#32,
  0x0082b683#32, 0x0102b703#32, 0x0202b783#32, 0x0282b803#32, 0x0302b883#32, 0x00ca1513#32,
  0x32056513#32, 0x010a9313#32, 0x00656533#32, 0x00000593#32, 0xad5fe0ef#32, 0xa59fe0ef#32,
  0x005b1293#32, 0x009282b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x001a8a93#32,
  0xfb3ae4e3#32, 0x0019d993#32, 0x001a0a13#32, 0x00200293#32, 0xf859fae3#32, 0x08010113#32,
  0x000012b7#32, 0x8f1fe06f#32
]
theorem codeAt_SG_gc_tb : CodeAt signImage 0x2650#64 SG_CODE_gc_tb := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1428).take 50 = SG_CODE_gc_tb := by decide +kernel
  exact h ▸ List.take_prefix 50 (signImage.code.drop 1428)
def SG_CODE_gc_gx : List (BitVec 32) := [
  0x000012b7#32, 0x0602b383#32, 0x0243de13#32, 0x001e7e13#32, 0x005e1e13#32, 0x00020eb7#32,
  0x060e8e93#32, 0x41ce8e33#32, 0x000e3e03#32, 0x030e1e13#32, 0x01c3c3b3#32, 0x0672b023#32,
  0xbd5fe06f#32
]
theorem codeAt_SG_gc_gx : CodeAt signImage 0x2718#64 SG_CODE_gc_gx := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1478).take 13 = SG_CODE_gc_gx := by decide +kernel
  exact h ▸ List.take_prefix 13 (signImage.code.drop 1478)
def SG_CODE_gc_l3 : List (BitVec 32) := [
  0x010004b7#32, 0xcb048493#32, 0x00741293#32, 0x005484b3#32, 0x0004bd83#32, 0x0604b283#32,
  0x00001337#32, 0x10033383#32, 0x0053de33#32, 0x00100e93#32, 0x01be9eb3#32, 0xfffe8e93#32,
  0x01de7933#32, 0x01b282b3#32, 0x0053d9b3#32, 0x00040513#32, 0x00194593#32, 0x00098613#32,
  0x00000693#32, 0x00559293#32, 0x00022337#32, 0x006282b3#32, 0x0002b503#32, 0x0082b583#32,
  0x0102b603#32, 0x000022b7#32, 0xa0a2b023#32, 0xa0b2b423#32, 0xa0c2b823#32, 0x0584b303#32,
  0x00100393#32, 0x006393b3#32, 0xfff38393#32, 0x00757b33#32, 0x000012b7#32, 0x0132b423#32,
  0x00001337#32, 0x08033383#32, 0x0072b823#32, 0x08833383#32, 0x0072bc23#32, 0x09033383#32,
  0x0272b023#32, 0x09833383#32, 0x0272b423#32, 0x0202b823#32, 0x0202bc23#32, 0x00841b93#32,
  0x024beb93#32, 0x00c91293#32, 0x005bebb3#32, 0x00000a13#32, 0x0684ba83#32, 0x000012b7#32,
  0x018a1313#32, 0x006be333#32, 0x0062b023#32, 0x00000293#32, 0x00001537#32, 0x04000593#32,
  0x04050613#32, 0x00000073#32, 0x00040513#32, 0x00100593#32, 0x000b0613#32, 0xcf1fe0ef#32,
  0x00051a63#32, 0x001a0a13#32, 0xfd5a62e3#32, 0x00100513#32, 0xdb1ff06f#32, 0x00341293#32,
  0x00001337#32, 0x0c030313#32, 0x00530333#32, 0x01433023#32, 0x00000a13#32, 0x00040513#32,
  0x00090593#32, 0x00098613#32, 0x00100693#32, 0x8b1ff0ef#32, 0x00000c93#32, 0x10000c13#32,
  0x019952b3#32, 0x0012c293#32, 0x018282b3#32, 0x00529293#32, 0x00020337#32, 0x006282b3#32,
  0x0002be03#32, 0x0082be83#32, 0x0102bf03#32, 0x000c9863#32, 0x0584bf83#32, 0x01fe5e33#32,
  0x01fe1e33#32, 0x00700f93#32, 0x01fc9663#32, 0x010e5e13#32, 0x010e1e13#32, 0x0784b303#32,
  0x01930333#32, 0x00531313#32, 0x000023b7#32, 0x00730333#32, 0x01c33023#32, 0x01d33423#32,
  0x01e33823#32, 0x001c5c13#32, 0x001c8c93#32, 0xf9bceae3#32, 0x00000513#32, 0xd05ff06f#32
]
theorem codeAt_SG_gc_l3 : CodeAt signImage 0x274c#64 SG_CODE_gc_l3 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1491).take 114 = SG_CODE_gc_l3 := by decide +kernel
  exact h ▸ List.take_prefix 114 (signImage.code.drop 1491)

/-! ### VF labels and function slices -/
abbrev VF_PC_start : BitVec 64 := 0x1000#64
abbrev VF_PC_ver_fail : BitVec 64 := 0x108c#64
abbrev VF_PC_hout_nodec : BitVec 64 := 0x1098#64
abbrev VF_PC_hout_nodem : BitVec 64 := 0x10d0#64
abbrev VF_PC_hash_merge_c : BitVec 64 := 0x1108#64
abbrev VF_PC_hash_merge_m : BitVec 64 := 0x1148#64
abbrev VF_PC_run_chain_c : BitVec 64 := 0x1198#64
abbrev VF_PC_run_chain_c_loop : BitVec 64 := 0x11bc#64
abbrev VF_PC_run_chain_c_done : BitVec 64 := 0x1230#64
abbrev VF_PC_unrank_shape : BitVec 64 := 0x1234#64
abbrev VF_PC_unrank_k_loop : BitVec 64 := 0x1264#64
abbrev VF_PC_unrank_hi_ok : BitVec 64 := 0x1274#64
abbrev VF_PC_unrank_d_loop : BitVec 64 := 0x127c#64
abbrev VF_PC_unrank_pick_done : BitVec 64 := 0x1298#64
abbrev VF_PC_check_hmsg : BitVec 64 := 0x12b8#64
abbrev VF_PC_check_hmsg_fail : BitVec 64 := 0x12f8#64
abbrev VF_PC_decode_hmsg : BitVec 64 := 0x1300#64
abbrev VF_PC_dec_edges_loop : BitVec 64 := 0x1368#64
abbrev VF_PC_dec_gl_hi_loop : BitVec 64 := 0x13d8#64
abbrev VF_PC_dec_gl_mid_loop : BitVec 64 := 0x140c#64
abbrev VF_PC_dec_gl_lo_loop : BitVec 64 := 0x145c#64
abbrev VF_PC_wots_eval_digest : BitVec 64 := 0x14dc#64
abbrev VF_PC_wed_extract : BitVec 64 := 0x1560#64
abbrev VF_PC_wed_lo_loop : BitVec 64 := 0x157c#64
abbrev VF_PC_wed_hi_loop : BitVec 64 := 0x159c#64
abbrev VF_PC_wed_fail : BitVec 64 := 0x15d8#64
abbrev VF_PC_divmod_u32 : BitVec 64 := 0x15e4#64
abbrev VF_PC_divmod_loop : BitVec 64 := 0x15f8#64
abbrev VF_PC_bit_get : BitVec 64 := 0x1620#64
abbrev VF_PC_load_le_bytes : BitVec 64 := 0x1674#64
abbrev VF_PC_load_le_loop : BitVec 64 := 0x1684#64
abbrev VF_PC_unpack_sig : BitVec 64 := 0x16a4#64
abbrev VF_PC_us_tail_load : BitVec 64 := 0x16dc#64
abbrev VF_PC_us_q13_grp : BitVec 64 := 0x1708#64
abbrev VF_PC_us_q13_inner : BitVec 64 := 0x1720#64
abbrev VF_PC_us_q10_inner : BitVec 64 := 0x1758#64
abbrev VF_PC_us_chk_top : BitVec 64 := 0x1788#64
abbrev VF_PC_us_mid_zero : BitVec 64 := 0x1864#64
abbrev VF_PC_us_mid_copy : BitVec 64 := 0x1888#64
abbrev VF_PC_us_chain_loop : BitVec 64 := 0x18b8#64
abbrev VF_PC_us_merkle_loop : BitVec 64 := 0x190c#64
abbrev VF_PC_us_chk15 : BitVec 64 := 0x1920#64
abbrev VF_PC_us_chk25 : BitVec 64 := 0x1930#64
abbrev VF_PC_us_chk34 : BitVec 64 := 0x1940#64
abbrev VF_PC_us_m_uncarried : BitVec 64 := 0x1950#64
abbrev VF_PC_us_m_carried : BitVec 64 := 0x1994#64
abbrev VF_PC_us_m_next : BitVec 64 := 0x1a0c#64
abbrev VF_PC_us_invalid : BitVec 64 := 0x1a20#64
abbrev VF_PC_us_exit : BitVec 64 := 0x1a24#64
abbrev VF_PC_bgs_verify : BitVec 64 := 0x1a48#64
abbrev VF_PC_bv_round_loop : BitVec 64 := 0x1a98#64
abbrev VF_PC_bv_chk5 : BitVec 64 := 0x1ad4#64
abbrev VF_PC_bv_chk11 : BitVec 64 := 0x1aec#64
abbrev VF_PC_bv_is_gl : BitVec 64 := 0x1b08#64
abbrev VF_PC_bv_shape_done : BitVec 64 := 0x1b18#64
abbrev VF_PC_bv_no_guard : BitVec 64 := 0x1b9c#64
abbrev VF_PC_bv_do_leaf : BitVec 64 := 0x1ba8#64
abbrev VF_PC_bv_climb_loop : BitVec 64 := 0x1be8#64
abbrev VF_PC_bv_sib_left : BitVec 64 := 0x1cf8#64
abbrev VF_PC_bv_do_merge : BitVec 64 := 0x1d10#64
abbrev VF_PC_bv_top5_swap : BitVec 64 := 0x1d98#64
abbrev VF_PC_bv_top5_hash : BitVec 64 := 0x1db0#64
abbrev VF_PC_bv_top_loop : BitVec 64 := 0x1ddc#64
abbrev VF_PC_bv_top_swap : BitVec 64 := 0x1e1c#64
abbrev VF_PC_bv_top_hash : BitVec 64 := 0x1e34#64
abbrev VF_PC_bv_top_done : BitVec 64 := 0x1e78#64
abbrev VF_PC_ht_verify : BitVec 64 := 0x1edc#64
abbrev VF_PC_hv_layer_loop : BitVec 64 := 0x1f14#64
abbrev VF_PC_hv_wbuf_zero : BitVec 64 := 0x1fec#64
abbrev VF_PC_hv_wots_loop : BitVec 64 := 0x2030#64
abbrev VF_PC_hv_xmss_loop : BitVec 64 := 0x20f8#64
abbrev VF_PC_hv_no_splice : BitVec 64 := 0x211c#64
abbrev VF_PC_hv_xmss_swap : BitVec 64 := 0x2144#64
abbrev VF_PC_hv_xmss_hash : BitVec 64 := 0x215c#64
abbrev VF_PC_hv_xmss_done : BitVec 64 := 0x21a0#64
abbrev VF_PC_hv_check_pk : BitVec 64 := 0x21d8#64
abbrev VF_PC_hv_fail : BitVec 64 := 0x21fc#64
abbrev VF_PC_hv_exit : BitVec 64 := 0x2200#64
/-- gc-F5: gate-carry hook after the `H_MSG` query (verify words 1193..1203). -/
abbrev VF_PC_gc_hook : BitVec 64 := 0x2238#64
/-- gc-F5: Merkle slot-41 carried dispatch (verify words 1204..1207). -/
abbrev VF_PC_gc_cstub : BitVec 64 := 0x2264#64
def VF_CODE_start : List (BitVec 32) := [
  0x6a4000ef#32, 0x08051463#32, 0x000012b7#32, 0x0a02b303#32, 0x0a82b383#32, 0x0b02be03#32,
  0x008e1e13#32, 0x003e6e13#32, 0x00001eb7#32, 0x01ceb023#32, 0x000eb423#32, 0x006eb823#32,
  0x007ebc23#32, 0x03003303#32, 0x026eb023#32, 0x03803303#32, 0x026eb423#32, 0x04003303#32,
  0x026eb823#32, 0x04803303#32, 0x026ebc23#32, 0x00000293#32, 0x00001537#32, 0x04000593#32,
  0x06050613#32, 0x00000073#32, 0x1d0010ef#32, 0x02050063#32, 0x290000ef#32, 0x1d5000ef#32,
  0x665000ef#32, 0x00051863#32, 0x00100293#32, 0x00000513#32, 0x00000073#32, 0x00100293#32,
  0x00100513#32, 0x00000073#32
]
theorem codeAt_VF_start : CodeAt verifyImage 0x1000#64 VF_CODE_start := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 0).take 38 = VF_CODE_start := by decide +kernel
  exact h ▸ List.take_prefix 38 (verifyImage.code.drop 0)
theorem codeAt_VF_hout_nodec : CodeAt verifyImage 0x1098#64 CODE_hout_nodec := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 38).take 14 = CODE_hout_nodec := by decide +kernel
  exact h ▸ List.take_prefix 14 (verifyImage.code.drop 38)
theorem codeAt_VF_hout_nodem : CodeAt verifyImage 0x10d0#64 CODE_hout_nodem := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 52).take 14 = CODE_hout_nodem := by decide +kernel
  exact h ▸ List.take_prefix 14 (verifyImage.code.drop 52)
theorem codeAt_VF_hash_merge_c : CodeAt verifyImage 0x1108#64 CODE_hash_merge_c := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 66).take 16 = CODE_hash_merge_c := by decide +kernel
  exact h ▸ List.take_prefix 16 (verifyImage.code.drop 66)
theorem codeAt_VF_hash_merge_m : CodeAt verifyImage 0x1148#64 CODE_hash_merge_m := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 82).take 20 = CODE_hash_merge_m := by decide +kernel
  exact h ▸ List.take_prefix 20 (verifyImage.code.drop 82)
theorem codeAt_VF_run_chain_c : CodeAt verifyImage 0x1198#64 CODE_run_chain_c := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 102).take 39 = CODE_run_chain_c := by decide +kernel
  exact h ▸ List.take_prefix 39 (verifyImage.code.drop 102)
theorem codeAt_VF_unrank_shape : CodeAt verifyImage 0x1234#64 CODE_unrank_shape := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 141).take 33 = CODE_unrank_shape := by decide +kernel
  exact h ▸ List.take_prefix 33 (verifyImage.code.drop 141)
theorem codeAt_VF_check_hmsg : CodeAt verifyImage 0x12b8#64 CODE_check_hmsg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 174).take 18 = CODE_check_hmsg := by decide +kernel
  exact h ▸ List.take_prefix 18 (verifyImage.code.drop 174)
theorem codeAt_VF_decode_hmsg : CodeAt verifyImage 0x1300#64 CODE_decode_hmsg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 192).take 119 = CODE_decode_hmsg := by decide +kernel
  exact h ▸ List.take_prefix 119 (verifyImage.code.drop 192)
theorem codeAt_VF_wots_eval_digest : CodeAt verifyImage 0x14dc#64 CODE_wots_eval_digest := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 311).take 66 = CODE_wots_eval_digest := by decide +kernel
  exact h ▸ List.take_prefix 66 (verifyImage.code.drop 311)
def VF_CODE_divmod_u32 : List (BitVec 32) := [
  0x000022b7#32, 0x99828293#32, 0x00002337#32, 0x90030313#32, 0x00000393#32, 0x0002be03#32,
  0x02039e93#32, 0x01ceeeb3#32, 0x02aedf33#32, 0x02aef3b3#32, 0x01e2b023#32, 0xff828293#32,
  0xfe62f2e3#32, 0x00038513#32, 0x00008067#32
]
theorem codeAt_VF_divmod_u32 : CodeAt verifyImage 0x15e4#64 VF_CODE_divmod_u32 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 377).take 15 = VF_CODE_divmod_u32 := by decide +kernel
  exact h ▸ List.take_prefix 15 (verifyImage.code.drop 377)
def VF_CODE_bit_get : List (BitVec 32) := [
  0x00355293#32, 0x00757313#32, 0x000023b7#32, 0x80038393#32, 0x005383b3#32, 0x0003ce03#32,
  0x0013ce83#32, 0x008e9e93#32, 0x01de6e33#32, 0x0023ce83#32, 0x010e9e93#32, 0x01de6e33#32,
  0x0033ce83#32, 0x018e9e93#32, 0x01de6e33#32, 0x006e5e33#32, 0x00100e93#32, 0x00be9eb3#32,
  0xfffe8e93#32, 0x01de7533#32, 0x00008067#32
]
theorem codeAt_VF_bit_get : CodeAt verifyImage 0x1620#64 VF_CODE_bit_get := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 392).take 21 = VF_CODE_bit_get := by decide +kernel
  exact h ▸ List.take_prefix 21 (verifyImage.code.drop 392)
def VF_CODE_load_le_bytes : List (BitVec 32) := [
  0x00050293#32, 0x00000513#32, 0x00000313#32, 0x00000393#32, 0x00728e33#32, 0x000e4e83#32,
  0x006e9eb3#32, 0x01d56533#32, 0x00830313#32, 0x00138393#32, 0xfeb3e4e3#32, 0x00008067#32
]
theorem codeAt_VF_load_le_bytes : CodeAt verifyImage 0x1674#64 VF_CODE_load_le_bytes := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 413).take 12 = VF_CODE_load_le_bytes := by decide +kernel
  exact h ▸ List.take_prefix 12 (verifyImage.code.drop 413)
def VF_CODE_unpack_sig : List (BitVec 32) := [
  0xfc010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32,
  0x03413423#32, 0x03513823#32, 0x00001437#32, 0xb2640413#32, 0x000024b7#32, 0x90048493#32,
  0x00000913#32, 0x01400993#32, 0x00040513#32, 0x00400593#32, 0xf91ff0ef#32, 0x00a4b023#32,
  0x00440413#32, 0x00848493#32, 0x00190913#32, 0xff3962e3#32, 0x00000413#32, 0x00d00493#32,
  0x00002937#32, 0x48c27537#32, 0x39550513#32, 0xed5ff0ef#32, 0x00000293#32, 0x00d00313#32,
  0x00500393#32, 0x02757e33#32, 0x02755533#32, 0x01c93823#32, 0x02090913#32, 0x00128293#32,
  0xfe62e6e3#32, 0x00140413#32, 0xfc9466e3#32, 0x001dd537#32, 0xd6550513#32, 0xe9dff0ef#32,
  0x00000293#32, 0x00800313#32, 0x00500393#32, 0x02757e33#32, 0x02755533#32, 0x01c93823#32,
  0x02090913#32, 0x00128293#32, 0xfe62e6e3#32, 0x02757a33#32, 0x000022b7#32, 0x93828293#32,
  0x06828313#32, 0xff82b383#32, 0x01c3d393#32, 0x0002be03#32, 0x01c3e3b3#32, 0x00828293#32,
  0xfe62eae3#32, 0x28039463#32, 0x000022b7#32, 0x9002b303#32, 0x9082b383#32, 0x02039393#32,
  0x00736333#32, 0x9102b383#32, 0x9182be03#32, 0x020e1e13#32, 0x01c3e3b3#32, 0x9202be03#32,
  0x9282be83#32, 0x020e9e93#32, 0x01de6e33#32, 0x9302be83#32, 0x00737a93#32, 0x00335f13#32,
  0x03d39f93#32, 0x01ff6f33#32, 0x000012b7#32, 0x0be2b023#32, 0x0033df13#32, 0x03de1f93#32,
  0x01ff6f33#32, 0x0be2b423#32, 0x003e5f13#32, 0x001f7f13#32, 0x0be2b823#32, 0x000012b7#32,
  0x004e5f13#32, 0x029f1f13#32, 0x029f5f13#32, 0x0de2b023#32, 0x01be5f13#32, 0x029f1f13#32,
  0x029f5f13#32, 0x0de2b423#32, 0x032e5f13#32, 0x03feff93#32, 0x00ef9f93#32, 0x01ff6f33#32,
  0x014a1a13#32, 0x014f6f33#32, 0x0de2b823#32, 0x006edf13#32, 0x02af1f13#32, 0x02af5f13#32,
  0x0de2bc23#32, 0x00002337#32, 0x80030293#32, 0x8c030313#32, 0x0002b023#32, 0x00828293#32,
  0xfe62ece3#32, 0x000012b7#32, 0xa7b28293#32, 0x00002337#32, 0x80030313#32, 0x00000393#32,
  0x0ab00e13#32, 0x00728eb3#32, 0x000ecf03#32, 0x00730eb3#32, 0x01ee8023#32, 0x00138393#32,
  0xffc3e6e3#32, 0x0b5305a3#32, 0x05000413#32, 0x000024b7#32, 0x00000913#32, 0x08700993#32,
  0x00000a13#32, 0x00040513#32, 0x00800593#32, 0xdb5ff0ef#32, 0x00a4b023#32, 0x00840513#32,
  0x00700593#32, 0xda5ff0ef#32, 0x00050a93#32, 0x000a0513#32, 0x00600593#32, 0xd41ff0ef#32,
  0x03851513#32, 0x00aaeab3#32, 0x0154b423#32, 0x00f40413#32, 0x02048493#32, 0x006a0a13#32,
  0x00190913#32, 0xfb396ce3#32, 0x00000913#32, 0x02a00993#32, 0x00000a93#32, 0x00500293#32,
  0x00591663#32, 0x00d00a93#32, 0x0780006f#32, 0x00f00293#32, 0x00591663#32, 0x00d00a93#32,
  0x0680006f#32, 0x01900293#32, 0x00591663#32, 0x00c00a93#32, 0x0580006f#32, 0x02200293#32,
  0x125910e3#32, 0x00b00a93#32, 0x0480006f#32, 0x00040513#32, 0x00800593#32, 0xd1dff0ef#32,
  0x00a4b023#32, 0x00840513#32, 0x00600593#32, 0xd0dff0ef#32, 0x00050a93#32, 0x000a0513#32,
  0x00d00593#32, 0xca9ff0ef#32, 0x03051513#32, 0x00aaeab3#32, 0x0154b423#32, 0x00e40413#32,
  0x00da0a13#32, 0x07c0006f#32, 0x00040513#32, 0x00800593#32, 0xcd9ff0ef#32, 0x02a13c23#32,
  0x00840513#32, 0x00400593#32, 0xcc9ff0ef#32, 0x00050f93#32, 0x01f4bc23#32, 0x000a0513#32,
  0x01d00293#32, 0x415285b3#32, 0xc5dff0ef#32, 0x03813303#32, 0x0184b383#32, 0x0004bc23#32,
  0x02051513#32, 0x00a3e3b3#32, 0x01531e33#32, 0x01c4b023#32, 0x04000e93#32, 0x415e8eb3#32,
  0x01d35f33#32, 0x01539fb3#32, 0x01ff6f33#32, 0x01e4b423#32, 0x00c40413#32, 0x01d00293#32,
  0x415282b3#32, 0x005a0a33#32, 0x02048493#32, 0x00190913#32, 0xef396ce3#32, 0x00000513#32,
  0x0080006f#32, 0x00100513#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32,
  0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x04010113#32, 0x00008067#32
]
theorem codeAt_VF_unpack_sig : CodeAt verifyImage 0x16a4#64 VF_CODE_unpack_sig := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 425).take 233 = VF_CODE_unpack_sig := by decide +kernel
  exact h ▸ List.take_prefix 233 (verifyImage.code.drop 425)
def VF_CODE_bgs_verify : List (BitVec 32) := [
  0xf9010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32,
  0x03413423#32, 0x03513823#32, 0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32,
  0x05a13c23#32, 0x07b13023#32, 0x000012b7#32, 0x1002ba03#32, 0x00000493#32, 0x00000913#32,
  0x00000993#32, 0x00b00413#32, 0x00341293#32, 0x00001337#32, 0x00530333#32, 0x17033a83#32,
  0x00001337#32, 0x11030313#32, 0x00530333#32, 0x00033b03#32, 0x00400b93#32, 0x00100c13#32,
  0x00000f93#32, 0x00041863#32, 0x00000c13#32, 0x00000c93#32, 0x0480006f#32, 0x00500293#32,
  0x00541a63#32, 0x00200c13#32, 0x01500c93#32, 0x00100f93#32, 0x0300006f#32, 0x00b00293#32,
  0x00541c63#32, 0x00300b93#32, 0x00300c13#32, 0x02e00c93#32, 0x00100f93#32, 0x0140006f#32,
  0x00241c93#32, 0x00500293#32, 0x00546463#32, 0x001c8c93#32, 0x080f8263#32, 0xfffc8293#32,
  0x00529293#32, 0x00002337#32, 0x00530333#32, 0x00033503#32, 0x00833583#32, 0x01033603#32,
  0x010002b7#32, 0x003c1313#32, 0x006282b3#32, 0x017282b3#32, 0xed02c383#32, 0x00641293#32,
  0x003b9313#32, 0x006282b3#32, 0x00001337#32, 0x006282b3#32, 0x2002b883#32, 0x41138833#32,
  0x00841693#32, 0x0046e693#32, 0x00ca9293#32, 0x0056e6b3#32, 0x014b1293#32, 0x0056e6b3#32,
  0x000a0713#32, 0x01800793#32, 0xe10ff0ef#32, 0x00060713#32, 0x00058693#32, 0x00050613#32,
  0x0100006f#32, 0x00000613#32, 0x00000693#32, 0x00000713#32, 0x00841513#32, 0x00856513#32,
  0x00ca9293#32, 0x00556533#32, 0x014b1293#32, 0x00556533#32, 0x000a0593#32, 0x00048793#32,
  0x00090813#32, 0x00098893#32, 0xd38ff0ef#32, 0xcc4ff0ef#32, 0x00050493#32, 0x00058913#32,
  0x00060993#32, 0x00000d13#32, 0xfffb8d93#32, 0x41ad8db3#32, 0x01ab52b3#32, 0x01000337#32,
  0x003c1393#32, 0x00730333#32, 0x01b30333#32, 0xed034883#32, 0x00841693#32, 0x00c6e693#32,
  0x00ca9313#32, 0x0066e6b3#32, 0x014d9313#32, 0x0066e6b3#32, 0x01729313#32, 0x0066e6b3#32,
  0x00048513#32, 0x00090593#32, 0x00098613#32, 0x000a0713#32, 0x01c00793#32, 0x00000813#32,
  0xd58ff0ef#32, 0x00050493#32, 0x00058913#32, 0x00060993#32, 0x01bc82b3#32, 0x00529293#32,
  0x00002337#32, 0x00530333#32, 0x00033503#32, 0x00833583#32, 0x01033603#32, 0x01000337#32,
  0x003c1393#32, 0x00730333#32, 0x01b30333#32, 0xed034383#32, 0x00641293#32, 0x003d9313#32,
  0x006282b3#32, 0x00001337#32, 0x006282b3#32, 0x2002b883#32, 0x41138833#32, 0x01ab52b3#32,
  0x0012c293#32, 0x00841693#32, 0x00c6e693#32, 0x00ca9313#32, 0x0066e6b3#32, 0x014d9313#32,
  0x0066e6b3#32, 0x01729313#32, 0x0066e6b3#32, 0x000a0713#32, 0x01c00793#32, 0xcccff0ef#32,
  0x01ab52b3#32, 0x0012f313#32, 0x02031063#32, 0x00050793#32, 0x00058813#32, 0x00060893#32,
  0x00048613#32, 0x00090693#32, 0x00098713#32, 0x01c0006f#32, 0x00060713#32, 0x00058693#32,
  0x00050613#32, 0x00048793#32, 0x00090813#32, 0x00098893#32, 0x0012d293#32, 0x00841513#32,
  0x01056513#32, 0x00ca9313#32, 0x00656533#32, 0x014d9313#32, 0x00656533#32, 0x01729313#32,
  0x00656533#32, 0x000a0593#32, 0xbd0ff0ef#32, 0xb5cff0ef#32, 0x00050493#32, 0x00058913#32,
  0x00060993#32, 0x001d0d13#32, 0xe97d6ce3#32, 0xfff40413#32, 0xd40450e3#32, 0x000012b7#32,
  0x1082ba83#32, 0x00003337#32, 0x0c033383#32, 0x0c833e03#32, 0x0d033e83#32, 0x001aff13#32,
  0x020f1063#32, 0x00048613#32, 0x00090693#32, 0x00098713#32, 0x00038793#32, 0x000e0813#32,
  0x000e8893#32, 0x01c0006f#32, 0x00038613#32, 0x000e0693#32, 0x000e8713#32, 0x00048793#32,
  0x00090813#32, 0x00098893#32, 0x001ada93#32, 0x00ca9513#32, 0x51456513#32, 0x000a0593#32,
  0xb48ff0ef#32, 0xb0cff0ef#32, 0x00050493#32, 0x00058913#32, 0x00060993#32, 0x00000413#32,
  0x00500b13#32, 0x08740293#32, 0x00529293#32, 0x00002337#32, 0x00530333#32, 0x00033383#32,
  0x00833e03#32, 0x01033e83#32, 0x001aff13#32, 0x020f1063#32, 0x00048613#32, 0x00090693#32,
  0x00098713#32, 0x00038793#32, 0x000e0813#32, 0x000e8893#32, 0x01c0006f#32, 0x00038613#32,
  0x000e0693#32, 0x000e8713#32, 0x00048793#32, 0x00090813#32, 0x00098893#32, 0x001ada93#32,
  0x00400293#32, 0x408282b3#32, 0x00829513#32, 0x01456513#32, 0x00ca9313#32, 0x00656533#32,
  0x000a0593#32, 0xaf4ff0ef#32, 0x00400293#32, 0x00540e63#32, 0xa70ff0ef#32, 0x00050493#32,
  0x00058913#32, 0x00060993#32, 0x00140413#32, 0xf76464e3#32, 0x000012b7#32, 0x00001337#32,
  0x0402b383#32, 0x08733023#32, 0x0482b383#32, 0x08733423#32, 0x0502b383#32, 0x08733823#32,
  0x0582b383#32, 0x08733c23#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32,
  0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32,
  0x05013c83#32, 0x05813d03#32, 0x06013d83#32, 0x07010113#32, 0x00008067#32
]
theorem codeAt_VF_bgs_verify : CodeAt verifyImage 0x1a48#64 VF_CODE_bgs_verify := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 658).take 293 = VF_CODE_bgs_verify := by decide +kernel
  exact h ▸ List.take_prefix 293 (verifyImage.code.drop 658)
def VF_CODE_ht_verify : List (BitVec 32) := [
  0xf9010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32,
  0x03413423#32, 0x03513823#32, 0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32,
  0x05a13c23#32, 0x00000413#32, 0x010004b7#32, 0xcb048493#32, 0x00741293#32, 0x005484b3#32,
  0x0604b283#32, 0x0004b303#32, 0x000013b7#32, 0x1003be03#32, 0x005e5eb3#32, 0x00100f13#32,
  0x006f1f33#32, 0xffff0f13#32, 0x01eef933#32, 0x006282b3#32, 0x005e59b3#32, 0x000012b7#32,
  0x00341313#32, 0x006282b3#32, 0x0c02b383#32, 0x00841e13#32, 0x024e6e13#32, 0x00c91e93#32,
  0x01de6e33#32, 0x01839e93#32, 0x01de6e33#32, 0x000012b7#32, 0x01c2b023#32, 0x0132b423#32,
  0x00001337#32, 0x08033383#32, 0x0072b823#32, 0x08833383#32, 0x0072bc23#32, 0x09033383#32,
  0x0272b023#32, 0x09833383#32, 0x0272b423#32, 0x0202b823#32, 0x0202bc23#32, 0x00000293#32,
  0x00001537#32, 0x04000593#32, 0x04050613#32, 0x00000073#32, 0x00040513#32, 0x00000593#32,
  0x00000613#32, 0xd0cff0ef#32, 0x22050463#32, 0x00058a13#32, 0x000012b7#32, 0x60028293#32,
  0x00001337#32, 0x78030313#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x00841293#32,
  0x01c2e293#32, 0x00c91313#32, 0x0062e2b3#32, 0x01899313#32, 0x0062e2b3#32, 0x00001337#32,
  0x60533023#32, 0x0104bb03#32, 0x0184bb83#32, 0x0704bc83#32, 0x0784bd03#32, 0x00000c13#32,
  0x00000a93#32, 0x015c82b3#32, 0x00529293#32, 0x00002337#32, 0x00530333#32, 0x00033503#32,
  0x00833583#32, 0x01033603#32, 0x003a9293#32, 0x00001337#32, 0x00530333#32, 0x50033803#32,
  0xfffb8393#32, 0x410388b3#32, 0x00841693#32, 0x0186e693#32, 0x00c91293#32, 0x0056e6b3#32,
  0x018a9293#32, 0x0056e6b3#32, 0x00098713#32, 0x02000793#32, 0x914ff0ef#32, 0x004a9293#32,
  0x00001337#32, 0x60830313#32, 0x00530333#32, 0x00a33023#32, 0x00367393#32, 0x03e39393#32,
  0x0075e3b3#32, 0x00733423#32, 0x00265393#32, 0x015393b3#32, 0x007c6c33#32, 0x001a8a93#32,
  0xf76aeae3#32, 0x000012b7#32, 0x7782bc23#32, 0x00000293#32, 0x00001637#32, 0x60060513#32,
  0x18000593#32, 0x04060613#32, 0x00000073#32, 0xff1fe0ef#32, 0x00050b93#32, 0x00058c13#32,
  0x00060c93#32, 0x0004bb03#32, 0x00000a93#32, 0x015d02b3#32, 0x00529293#32, 0x00002337#32,
  0x00530333#32, 0x00033383#32, 0x00833e03#32, 0x01033e83#32, 0x000a9463#32, 0x0143e3b3#32,
  0x01595f33#32, 0x001f7f93#32, 0x020f9063#32, 0x000b8613#32, 0x000c0693#32, 0x000c8713#32,
  0x00038793#32, 0x000e0813#32, 0x000e8893#32, 0x01c0006f#32, 0x00038613#32, 0x000e0693#32,
  0x000e8713#32, 0x000b8793#32, 0x000c0813#32, 0x000c8893#32, 0x001a8293#32, 0x001f5313#32,
  0x00841513#32, 0x02056513#32, 0x00c29393#32, 0x00756533#32, 0x01031393#32, 0x00756533#32,
  0x00098593#32, 0xfc9fe0ef#32, 0x001a8a93#32, 0x016a8c63#32, 0xf45fe0ef#32, 0x00050b93#32,
  0x00058c13#32, 0x00060c93#32, 0xf5dff06f#32, 0x00300293#32, 0x02540a63#32, 0x000012b7#32,
  0x00001337#32, 0x0402b383#32, 0x08733023#32, 0x0482b383#32, 0x08733423#32, 0x0502b383#32,
  0x08733823#32, 0x0582b383#32, 0x08733c23#32, 0x00140413#32, 0xd41ff06f#32, 0xef9fe0ef#32,
  0x03d61293#32, 0x0055e5b3#32, 0x02003303#32, 0x02803383#32, 0x00651863#32, 0x00759663#32,
  0x00000513#32, 0x0080006f#32, 0x00100513#32, 0x00013083#32, 0x00813403#32, 0x01013483#32,
  0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32,
  0x04813c03#32, 0x05013c83#32, 0x05813d03#32, 0x07010113#32, 0x00008067#32
]
theorem codeAt_VF_ht_verify : CodeAt verifyImage 0x1edc#64 VF_CODE_ht_verify := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 951).take 215 = VF_CODE_ht_verify := by decide +kernel
  exact h ▸ List.take_prefix 215 (verifyImage.code.drop 951)

/-- gc-F5 hook (11 insns at `0x22a4`, reached by `jal ra` from verify word 28): `c16 = w0 >>> 48`,
clear `w0` bits `48..63` in the digest buffer, OR `c16` into Merkle slot 41 `lo64` (`0x3620`), then
tail-call `check_hmsg` (which returns to word 29). -/
def VF_CODE_gc_hook : List (BitVec 32) := [
  0x000012b7#32, 0x0602b303#32, 0x03035393#32, 0x01031313#32, 0x01035313#32, 0x0662b023#32,
  0x00003e37#32, 0x600e3303#32, 0x00736333#32, 0x606e3023#32, 0x858ff06f#32
]
theorem codeAt_VF_gc_hook : CodeAt verifyImage 0x2238#64 VF_CODE_gc_hook := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1166).take 11 = VF_CODE_gc_hook := by decide +kernel
  exact h ▸ List.take_prefix 11 (verifyImage.code.drop 1166)
/-- gc-F5 slot-41 dispatch (4 insns at `0x22d0`, reached from the slot-34 test, verify word 599):
`j = 41` takes the carried path with `P = 16`, every other `j` the uncarried path. -/
def VF_CODE_gc_cstub : List (BitVec 32) := [
  0x02900293#32, 0xee591463#32, 0x01000a93#32, 0xf24ff06f#32
]
theorem codeAt_VF_gc_cstub : CodeAt verifyImage 0x2264#64 VF_CODE_gc_cstub := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1177).take 4 = VF_CODE_gc_cstub := by decide +kernel
  exact h ▸ List.take_prefix 4 (verifyImage.code.drop 1177)

end ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
