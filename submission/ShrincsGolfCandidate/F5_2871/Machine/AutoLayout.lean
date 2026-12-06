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
/-- 37 u64 slots `0x3800 .. 0x3928` holding the 32-bit limbs of the tail integer (`muladd_u32` / `divmod_u32`; replaces `ADDR_TAIL` for the 2853 codec). -/
abbrev ADDR_LIMBS : BitVec 64 := 0x3800#64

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
  0x000012b7#32, 0x0402b503#32, 0x0482b583#32, 0x00759593#32, 0x0075d593#32, 0x0502b303#32, 0x09b00613#32, 0x02c37333#32,
  0x00500613#32, 0x02c353b3#32, 0x02c37633#32, 0x03939393#32, 0x0075e5b3#32, 0x00008067#32
]
theorem codeAt_KG_hout_nodec : CodeAt keygenImage 0x11e4#64 CODE_hout_nodec := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 121).take 14 = CODE_hout_nodec := by decide +kernel
  exact h ▸ List.take_prefix 14 (keygenImage.code.drop 121)
def CODE_hout_nodem : List (BitVec 32) := [
  0x000012b7#32, 0x0402b503#32, 0x0482b583#32, 0x00859593#32, 0x0085d593#32, 0x0502b303#32, 0x09b00613#32, 0x02c37333#32,
  0x00500613#32, 0x02c353b3#32, 0x02c37633#32, 0x03839393#32, 0x0075e5b3#32, 0x00008067#32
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
  0x000f8513#32, 0x04000593#32, 0x040f8613#32, 0x00000073#32, 0x00063e03#32, 0x00863e83#32, 0x007e9e93#32, 0x007ede93#32,
  0x01063303#32, 0x09b00f13#32, 0x03e37333#32, 0x00500f13#32, 0x03e353b3#32, 0x03e37f33#32, 0x03939393#32, 0x007eeeb3#32,
  0x00180813#32, 0xfff88893#32, 0xf8089ee3#32, 0x000e0513#32, 0x000e8593#32, 0x000f0613#32, 0x00008067#32
]
theorem codeAt_KG_run_chain_c : CodeAt keygenImage 0x12a4#64 CODE_run_chain_c := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 169).take 39 = CODE_run_chain_c := by decide +kernel
  exact h ▸ List.take_prefix 39 (keygenImage.code.drop 169)

/-! ### SG labels and function slices -/
abbrev SG_PC_start : BitVec 64 := 0x1000#64
abbrev SG_PC_sg_fts_loop : BitVec 64 := 0x1090#64
abbrev SG_PC_sg_fts_ok : BitVec 64 := 0x10c8#64
abbrev SG_PC_sg_fail : BitVec 64 := 0x1100#64
abbrev SG_PC_hout_nodec : BitVec 64 := 0x110c#64
abbrev SG_PC_hout_nodem : BitVec 64 := 0x1144#64
abbrev SG_PC_hash_merge_c : BitVec 64 := 0x117c#64
abbrev SG_PC_hash_merge_m : BitVec 64 := 0x11bc#64
abbrev SG_PC_run_chain_c : BitVec 64 := 0x120c#64
abbrev SG_PC_run_chain_c_loop : BitVec 64 := 0x1230#64
abbrev SG_PC_run_chain_c_done : BitVec 64 := 0x12a4#64
abbrev SG_PC_unrank_shape : BitVec 64 := 0x12a8#64
abbrev SG_PC_unrank_k_loop : BitVec 64 := 0x12d8#64
abbrev SG_PC_unrank_hi_ok : BitVec 64 := 0x12e8#64
abbrev SG_PC_unrank_d_loop : BitVec 64 := 0x12f0#64
abbrev SG_PC_unrank_pick_done : BitVec 64 := 0x130c#64
abbrev SG_PC_check_hmsg : BitVec 64 := 0x132c#64
abbrev SG_PC_check_hmsg_fail : BitVec 64 := 0x136c#64
abbrev SG_PC_decode_hmsg : BitVec 64 := 0x1374#64
abbrev SG_PC_dec_edges_loop : BitVec 64 := 0x13dc#64
abbrev SG_PC_dec_gl_hi_loop : BitVec 64 := 0x144c#64
abbrev SG_PC_dec_gl_mid_loop : BitVec 64 := 0x1480#64
abbrev SG_PC_dec_gl_lo_loop : BitVec 64 := 0x14d0#64
abbrev SG_PC_wots_eval_digest : BitVec 64 := 0x1550#64
abbrev SG_PC_wed_extract : BitVec 64 := 0x15d4#64
abbrev SG_PC_wed_lo_loop : BitVec 64 := 0x15f0#64
abbrev SG_PC_wed_hi_loop : BitVec 64 := 0x1610#64
abbrev SG_PC_wed_fail : BitVec 64 := 0x164c#64
abbrev SG_PC_muladd_u32 : BitVec 64 := 0x1658#64
abbrev SG_PC_muladd_loop : BitVec 64 := 0x166c#64
abbrev SG_PC_bit_put : BitVec 64 := 0x1694#64
abbrev SG_PC_store_le_bytes : BitVec 64 := 0x16ec#64
abbrev SG_PC_store_le_loop : BitVec 64 := 0x16f0#64
abbrev SG_PC_pack_sig : BitVec 64 := 0x1708#64
abbrev SG_PC_ps_mid_zero : BitVec 64 := 0x1738#64
abbrev SG_PC_ps_chain_loop : BitVec 64 := 0x1758#64
abbrev SG_PC_ps_merkle_loop : BitVec 64 := 0x17a4#64
abbrev SG_PC_ps_chk15 : BitVec 64 := 0x17b8#64
abbrev SG_PC_ps_chk25 : BitVec 64 := 0x17c8#64
abbrev SG_PC_ps_chk34 : BitVec 64 := 0x17d8#64
abbrev SG_PC_ps_m_uncarried : BitVec 64 := 0x17e8#64
abbrev SG_PC_ps_m_carried : BitVec 64 := 0x1824#64
abbrev SG_PC_ps_m_next : BitVec 64 := 0x1888#64
abbrev SG_PC_ps_mid_copy : BitVec 64 := 0x18ac#64
abbrev SG_PC_ps_tail_zero : BitVec 64 := 0x199c#64
abbrev SG_PC_ps_q10_pack : BitVec 64 := 0x19c0#64
abbrev SG_PC_ps_q13_grp : BitVec 64 := 0x19e4#64
abbrev SG_PC_ps_q13_pack : BitVec 64 := 0x1a04#64
abbrev SG_PC_ps_tail_store : BitVec 64 := 0x1a44#64
abbrev SG_PC_bgs_build_owner : BitVec 64 := 0x1708#64
abbrev SG_PC_bo_chk5 : BitVec 64 := 0x1778#64
abbrev SG_PC_bo_chk11 : BitVec 64 := 0x1790#64
abbrev SG_PC_bo_gl : BitVec 64 := 0x17ac#64
abbrev SG_PC_bo_meta_done : BitVec 64 := 0x17bc#64
abbrev SG_PC_bo_lf_loop : BitVec 64 := 0x17ec#64
abbrev SG_PC_bo_guard_full : BitVec 64 := 0x1930#64
abbrev SG_PC_bo_no_guard : BitVec 64 := 0x193c#64
abbrev SG_PC_bo_guard_done : BitVec 64 := 0x1948#64
abbrev SG_PC_bo_child_zero : BitVec 64 := 0x1980#64
abbrev SG_PC_bo_leaf_hash : BitVec 64 := 0x198c#64
abbrev SG_PC_bo_stack_loop : BitVec 64 := 0x19c0#64
abbrev SG_PC_bo_edge_full : BitVec 64 := 0x1acc#64
abbrev SG_PC_bo_edge_done : BitVec 64 := 0x1ad4#64
abbrev SG_PC_bo_stack_merge : BitVec 64 := 0x1b0c#64
abbrev SG_PC_bo_lf_next : BitVec 64 := 0x1b80#64
abbrev SG_PC_bgs_sign : BitVec 64 := 0x1bd4#64
abbrev SG_PC_bs_round_loop : BitVec 64 := 0x1c04#64
abbrev SG_PC_bs_not_r0 : BitVec 64 := 0x1c10#64
abbrev SG_PC_bs_ow_loop : BitVec 64 := 0x1c28#64
abbrev SG_PC_bs_top5_loop : BitVec 64 := 0x1cbc#64
abbrev SG_PC_bs_top_lvl : BitVec 64 := 0x1d18#64
abbrev SG_PC_bs_top_pair : BitVec 64 := 0x1d60#64
abbrev SG_PC_bs_top_done : BitVec 64 := 0x1dd8#64
abbrev SG_PC_wots_leaf_sign : BitVec 64 := 0x1e30#64
abbrev SG_PC_wl_wbuf_zero : BitVec 64 := 0x1ea0#64
abbrev SG_PC_wl_loop : BitVec 64 := 0x1ed8#64
abbrev SG_PC_wl_no_tap : BitVec 64 := 0x1fc4#64
abbrev SG_PC_wl_store_end : BitVec 64 := 0x1fdc#64
abbrev SG_PC_ht_sign : BitVec 64 := 0x2074#64
abbrev SG_PC_hs_layer_loop : BitVec 64 := 0x20b0#64
abbrev SG_PC_hs_grind_loop : BitVec 64 := 0x217c#64
abbrev SG_PC_hs_grind_ok : BitVec 64 := 0x21c8#64
abbrev SG_PC_hs_tree_loop : BitVec 64 := 0x21e4#64
abbrev SG_PC_hs_compute_leaf : BitVec 64 := 0x2204#64
abbrev SG_PC_hs_have_leaf : BitVec 64 := 0x2228#64
abbrev SG_PC_hs_stack_loop : BitVec 64 := 0x2230#64
abbrev SG_PC_hs_auth_store : BitVec 64 := 0x2264#64
abbrev SG_PC_hs_no_auth_tap : BitVec 64 := 0x2270#64
abbrev SG_PC_hs_stack_merge : BitVec 64 := 0x2298#64
abbrev SG_PC_hs_root_ready : BitVec 64 := 0x2300#64
abbrev SG_PC_hs_tree_next : BitVec 64 := 0x2330#64
abbrev SG_PC_hs_exit : BitVec 64 := 0x2348#64
def SG_CODE_start : List (BitVec 32) := [
  0x384010ef#32, 0x00200313#32, 0x0062b023#32, 0x0002b423#32, 0x01003303#32, 0x01803383#32,
  0x0062b823#32, 0x0072bc23#32, 0x03003303#32, 0x0262b023#32, 0x03803303#32, 0x0262b423#32,
  0x04003303#32, 0x0262b823#32, 0x04803303#32, 0x0262bc23#32, 0x00000293#32, 0x00001537#32,
  0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0x000012b7#32, 0x04028293#32,
  0x0002b403#32, 0x0082b483#32, 0x0102b903#32, 0x00197913#32, 0x000012b7#32, 0x00891313#32,
  0x00336313#32, 0x0062b023#32, 0x0002b423#32, 0x0092bc23#32, 0x00000993#32, 0x02000a37#32,
  0x01344333#32, 0x000012b7#32, 0x0062b823#32, 0x00000293#32, 0x00001537#32, 0x04000593#32,
  0x00001637#32, 0x06060613#32, 0x00000073#32, 0x398010ef#32, 0x00051863#32, 0x00198993#32,
  0xfd49e8e3#32, 0x03c0006f#32, 0x01344333#32, 0x000012b7#32, 0x0a028293#32, 0x0062b023#32,
  0x0092b423#32, 0x0122b823#32, 0x294000ef#32, 0x2f1000ef#32, 0x78d000ef#32, 0x00051a63#32,
  0x568010ef#32, 0x00100293#32, 0x00000513#32, 0x00000073#32, 0x00100293#32, 0x00100513#32,
  0x00000073#32
]
theorem codeAt_SG_start : CodeAt signImage 0x1000#64 SG_CODE_start := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 0).take 67 = SG_CODE_start := by decide +kernel
  exact h ▸ List.take_prefix 67 (signImage.code.drop 0)
theorem codeAt_SG_hout_nodec : CodeAt signImage 0x110c#64 CODE_hout_nodec := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 67).take 14 = CODE_hout_nodec := by decide +kernel
  exact h ▸ List.take_prefix 14 (signImage.code.drop 67)
theorem codeAt_SG_hout_nodem : CodeAt signImage 0x1144#64 CODE_hout_nodem := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 81).take 14 = CODE_hout_nodem := by decide +kernel
  exact h ▸ List.take_prefix 14 (signImage.code.drop 81)
def CODE_hash_merge_c : List (BitVec 32) := [
  0x00001337#32, 0x00a33023#32, 0x00b33423#32, 0x00c33823#32, 0x00d33c23#32, 0x02f33023#32, 0x03033423#32, 0x02e33823#32,
  0x03133c23#32, 0x00000293#32, 0x00030513#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0x00008067#32
]
theorem codeAt_SG_hash_merge_c : CodeAt signImage 0x117c#64 CODE_hash_merge_c := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 95).take 16 = CODE_hash_merge_c := by decide +kernel
  exact h ▸ List.take_prefix 16 (signImage.code.drop 95)
theorem codeAt_SG_hash_merge_m : CodeAt signImage 0x11bc#64 CODE_hash_merge_m := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 111).take 20 = CODE_hash_merge_m := by decide +kernel
  exact h ▸ List.take_prefix 20 (signImage.code.drop 111)
theorem codeAt_SG_run_chain_c : CodeAt signImage 0x120c#64 CODE_run_chain_c := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 131).take 39 = CODE_run_chain_c := by decide +kernel
  exact h ▸ List.take_prefix 39 (signImage.code.drop 131)
def CODE_unrank_shape : List (BitVec 32) := [
  0x010002b7#32, 0xed028293#32, 0x00351313#32, 0x006282b3#32, 0x0052c683#32, 0x0062c703#32, 0x0072c303#32, 0x00431313#32,
  0x010007b7#32, 0xef078793#32, 0x006787b3#32, 0x00000813#32, 0x01028333#32, 0x00034383#32, 0x00e3e463#32, 0x00070393#32,
  0x00000e13#32, 0x02038063#32, 0x41c70eb3#32, 0x01d78eb3#32, 0x000ecf03#32, 0x01e5e863#32, 0x41e585b3#32, 0x001e0e13#32,
  0xfe7e64e3#32, 0x00381e93#32, 0x01d60eb3#32, 0x01ceb023#32, 0x41c70733#32, 0x01078793#32, 0x00180813#32, 0xfad86ae3#32,
  0x00008067#32
]
theorem codeAt_SG_unrank_shape : CodeAt signImage 0x12a8#64 CODE_unrank_shape := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 170).take 33 = CODE_unrank_shape := by decide +kernel
  exact h ▸ List.take_prefix 33 (signImage.code.drop 170)
def CODE_check_hmsg : List (BitVec 32) := [
  0x000012b7#32, 0x06028293#32, 0x01000337#32, 0xeb030313#32, 0x0002b383#32, 0x0253d393#32, 0x68700e13#32, 0x03c3f263#32,
  0x0102b383#32, 0x00033e03#32, 0x01c3fc63#32, 0x0182b383#32, 0x01033e03#32, 0x01c3f663#32, 0x00100513#32, 0x00008067#32,
  0x00000513#32, 0x00008067#32
]
theorem codeAt_SG_check_hmsg : CodeAt signImage 0x132c#64 CODE_check_hmsg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 203).take 18 = CODE_check_hmsg := by decide +kernel
  exact h ▸ List.take_prefix 18 (signImage.code.drop 203)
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
theorem codeAt_SG_decode_hmsg : CodeAt signImage 0x1374#64 CODE_decode_hmsg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 221).take 119 = CODE_decode_hmsg := by decide +kernel
  exact h ▸ List.take_prefix 119 (signImage.code.drop 221)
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
theorem codeAt_SG_wots_eval_digest : CodeAt signImage 0x1550#64 CODE_wots_eval_digest := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 340).take 66 = CODE_wots_eval_digest := by decide +kernel
  exact h ▸ List.take_prefix 66 (signImage.code.drop 340)
def SG_CODE_muladd_u32 : List (BitVec 32) := [
  0x000042b7#32, 0x80028293#32, 0x00004337#32, 0x98030313#32, 0x00058393#32, 0x0002be03#32,
  0x02ae0eb3#32, 0x007e8eb3#32, 0x020e9f13#32, 0x020f5f13#32, 0x020ed393#32, 0x01e2b023#32,
  0x00828293#32, 0xfe62e0e3#32, 0x00008067#32
]
theorem codeAt_SG_muladd_u32 : CodeAt signImage 0x1658#64 SG_CODE_muladd_u32 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 406).take 15 = SG_CODE_muladd_u32 := by decide +kernel
  exact h ▸ List.take_prefix 15 (signImage.code.drop 406)
def SG_CODE_bit_put : List (BitVec 32) := [
  0x00355293#32, 0x00757313#32, 0x000023b7#32, 0x80038393#32, 0x005383b3#32, 0x00659e33#32,
  0x0003ce83#32, 0x01ceeeb3#32, 0x01d38023#32, 0x008e5e13#32, 0x0013ce83#32, 0x01ceeeb3#32,
  0x01d380a3#32, 0x008e5e13#32, 0x0023ce83#32, 0x01ceeeb3#32, 0x01d38123#32, 0x008e5e13#32,
  0x0033ce83#32, 0x01ceeeb3#32, 0x01d381a3#32, 0x00008067#32
]
theorem codeAt_SG_bit_put : CodeAt signImage 0x1694#64 SG_CODE_bit_put := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 421).take 22 = SG_CODE_bit_put := by decide +kernel
  exact h ▸ List.take_prefix 22 (signImage.code.drop 421)
def SG_CODE_store_le_bytes : List (BitVec 32) := [
  0x00000293#32, 0x00550333#32, 0x00b30023#32, 0x0085d593#32, 0x00128293#32, 0xfec2e8e3#32,
  0x00008067#32
]
theorem codeAt_SG_store_le_bytes : CodeAt signImage 0x16ec#64 SG_CODE_store_le_bytes := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 443).take 7 = SG_CODE_store_le_bytes := by decide +kernel
  exact h ▸ List.take_prefix 7 (signImage.code.drop 443)
def SG_CODE_pack_sig : List (BitVec 32) := [

]
theorem codeAt_SG_pack_sig : CodeAt signImage 0x1708#64 SG_CODE_pack_sig := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 450).take 0 = SG_CODE_pack_sig := by decide +kernel
  exact h ▸ List.take_prefix 0 (signImage.code.drop 450)
def SG_CODE_bgs_build_owner : List (BitVec 32) := [
  0xf7010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32,
  0x03413423#32, 0x03513823#32, 0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32,
  0x05a13c23#32, 0x07b13023#32, 0x00050413#32, 0x00058493#32, 0x00060913#32, 0x00068993#32,
  0x000012b7#32, 0x10028293#32, 0x0002ba03#32, 0x00400a93#32, 0x00100b13#32, 0x00000293#32,
  0x00041863#32, 0x00000b13#32, 0x00000313#32, 0x0480006f#32, 0x00500393#32, 0x00741a63#32,
  0x00200b13#32, 0x00100293#32, 0x01500313#32, 0x0300006f#32, 0x00b00393#32, 0x00741c63#32,
  0x00300a93#32, 0x00300b13#32, 0x00100293#32, 0x02e00313#32, 0x0140006f#32, 0x00241313#32,
  0x00500393#32, 0x00746463#32, 0x00130313#32, 0x06513423#32, 0x06613823#32, 0x00341393#32,
  0x00001e37#32, 0x110e0e13#32, 0x007e0e33#32, 0x000e3e03#32, 0x07c13c23#32, 0x00100393#32,
  0x015393b3#32, 0x08713023#32, 0x00000b93#32, 0x06813283#32, 0x14028663#32, 0x000012b7#32,
  0x00841313#32, 0x00136313#32, 0x00c49393#32, 0x00736333#32, 0x014b9393#32, 0x00736333#32,
  0x0062b023#32, 0x0142b423#32, 0x00003303#32, 0x00803383#32, 0x0062b823#32, 0x0072bc23#32,
  0x0202b023#32, 0x0202b423#32, 0x0202b823#32, 0x0202bc23#32, 0x00000293#32, 0x00001537#32,
  0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0x8bdff0ef#32, 0x010002b7#32,
  0xed028293#32, 0x003b1313#32, 0x006282b3#32, 0x015282b3#32, 0x0002c383#32, 0x00841693#32,
  0x0046e693#32, 0x00c49293#32, 0x0056e6b3#32, 0x014b9293#32, 0x0056e6b3#32, 0x000a0713#32,
  0x01800793#32, 0x00000813#32, 0x0a098063#32, 0x07813283#32, 0x085b9c63#32, 0x00641293#32,
  0x003a9313#32, 0x006282b3#32, 0x00001337#32, 0x20030313#32, 0x006282b3#32, 0x0002be03#32,
  0x41c388b3#32, 0x08d13423#32, 0x94dff0ef#32, 0x07013283#32, 0xfff28293#32, 0x00529293#32,
  0x00002337#32, 0x00530333#32, 0x00a33023#32, 0x00b33423#32, 0x00c33823#32, 0x010002b7#32,
  0xed028293#32, 0x003b1313#32, 0x006282b3#32, 0x015282b3#32, 0x0002c383#32, 0x00641293#32,
  0x003a9313#32, 0x006282b3#32, 0x00001337#32, 0x20030313#32, 0x006282b3#32, 0x0002b883#32,
  0x41138833#32, 0x08813683#32, 0x000a0713#32, 0x01800793#32, 0x8e5ff0ef#32, 0x01c0006f#32,
  0x00038893#32, 0x8d9ff0ef#32, 0x0100006f#32, 0x00000513#32, 0x00000593#32, 0x00000613#32,
  0x00060713#32, 0x00058693#32, 0x00050613#32, 0x00b00293#32, 0x02540463#32, 0x00f4f293#32,
  0x00429293#32, 0x017282b3#32, 0x00529293#32, 0x005902b3#32, 0x0002b783#32, 0x0082b803#32,
  0x0102b883#32, 0x0100006f#32, 0x00000793#32, 0x00000813#32, 0x00000893#32, 0x00841513#32,
  0x00856513#32, 0x00c49293#32, 0x00556533#32, 0x014b9293#32, 0x00556533#32, 0x000a0593#32,
  0xfd4ff0ef#32, 0xf60ff0ef#32, 0x00050c13#32, 0x00058c93#32, 0x00060d13#32, 0x00000d93#32,
  0xfffa8f13#32, 0x41bf0f33#32, 0x01bbdfb3#32, 0x010002b7#32, 0xed028293#32, 0x003b1313#32,
  0x006282b3#32, 0x01e282b3#32, 0x0002c383#32, 0x00841693#32, 0x00c6e693#32, 0x00c49293#32,
  0x0056e6b3#32, 0x014f1293#32, 0x0056e6b3#32, 0x017f9293#32, 0x0056e6b3#32, 0x000c0513#32,
  0x000c8593#32, 0x000d0613#32, 0x000a0713#32, 0x01c00793#32, 0x00000813#32, 0x0a098863#32,
  0x07813283#32, 0x01b2d2b3#32, 0x0012c293#32, 0x0a5f9063#32, 0x00641293#32, 0x003f1313#32,
  0x006282b3#32, 0x00001337#32, 0x20030313#32, 0x006282b3#32, 0x0002be03#32, 0x41c388b3#32,
  0x08d13423#32, 0xfb8ff0ef#32, 0xfffa8f13#32, 0x41bf0f33#32, 0x07013283#32, 0x01e282b3#32,
  0x00529293#32, 0x00002337#32, 0x00530333#32, 0x00a33023#32, 0x00b33423#32, 0x00c33823#32,
  0x010002b7#32, 0xed028293#32, 0x003b1313#32, 0x006282b3#32, 0x01e282b3#32, 0x0002c383#32,
  0x00641293#32, 0x003f1313#32, 0x006282b3#32, 0x00001337#32, 0x20030313#32, 0x006282b3#32,
  0x0002b883#32, 0x41138833#32, 0x08813683#32, 0x000a0713#32, 0x01c00793#32, 0xf48ff0ef#32,
  0x00c0006f#32, 0x00038893#32, 0xf3cff0ef#32, 0x00050c13#32, 0x00058c93#32, 0x00060d13#32,
  0x01bbdfb3#32, 0x001ff293#32, 0x02029263#32, 0x005d9293#32, 0x00002337#32, 0xd0030313#32,
  0x00530333#32, 0x01833023#32, 0x01933423#32, 0x01a33823#32, 0x0780006f#32, 0x005d9293#32,
  0x00002337#32, 0xd0030313#32, 0x00530333#32, 0x00033603#32, 0x00833683#32, 0x01033703#32,
  0x000c0793#32, 0x000c8813#32, 0x000d0893#32, 0xfffa8f13#32, 0x41bf0f33#32, 0x001fdf93#32,
  0x00841513#32, 0x01056513#32, 0x00c49293#32, 0x00556533#32, 0x014f1293#32, 0x00556533#32,
  0x017f9293#32, 0x00556533#32, 0x000a0593#32, 0xe18ff0ef#32, 0xda4ff0ef#32, 0x00050c13#32,
  0x00058c93#32, 0x00060d13#32, 0x001d8d93#32, 0xe55de2e3#32, 0x001b8b93#32, 0x08013283#32,
  0xc65be2e3#32, 0x000c0513#32, 0x000c8593#32, 0x000d0613#32, 0x00013083#32, 0x00813403#32,
  0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32,
  0x04013b83#32, 0x04813c03#32, 0x05013c83#32, 0x05813d03#32, 0x06013d83#32, 0x09010113#32,
  0x00008067#32
]
theorem codeAt_SG_bgs_build_owner : CodeAt signImage 0x1708#64 SG_CODE_bgs_build_owner := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 450).take 307 = SG_CODE_bgs_build_owner := by decide +kernel
  exact h ▸ List.take_prefix 307 (signImage.code.drop 450)
def SG_CODE_bgs_sign : List (BitVec 32) := [
  0xfb010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32,
  0x03413423#32, 0x03513823#32, 0x03613c23#32, 0x00b00413#32, 0x000044b7#32, 0x00006937#32,
  0x10000a13#32, 0x00041463#32, 0x04000a13#32, 0x00341293#32, 0x00001337#32, 0x17030313#32,
  0x00530333#32, 0x00033a83#32, 0x00000993#32, 0x00040513#32, 0x00098593#32, 0x00090613#32,
  0x415986b3#32, 0x0016b693#32, 0xacdff0ef#32, 0x00599293#32, 0x005482b3#32, 0x00a2b023#32,
  0x00b2b423#32, 0x00c2b823#32, 0x00198993#32, 0xfd49e8e3#32, 0x00048293#32, 0x00090493#32,
  0x00028913#32, 0xfff40413#32, 0xf8045ce3#32, 0x000012b7#32, 0x10028293#32, 0x0002bb03#32,
  0x000012b7#32, 0x10828293#32, 0x0002ba83#32, 0x001ac293#32, 0x00529293#32, 0x005902b3#32,
  0x00003337#32, 0x0c030313#32, 0x0002b383#32, 0x00733023#32, 0x0082b383#32, 0x00733423#32,
  0x0102b383#32, 0x00733823#32, 0x00000993#32, 0x02000a13#32, 0x00699293#32, 0x005902b3#32,
  0x0002b603#32, 0x0082b683#32, 0x0102b703#32, 0x0202b783#32, 0x0282b803#32, 0x0302b883#32,
  0x00c99513#32, 0x51456513#32, 0x000b0593#32, 0xc94ff0ef#32, 0xc58ff0ef#32, 0x00599293#32,
  0x00008337#32, 0x00530333#32, 0x00a33023#32, 0x00b33423#32, 0x00c33823#32, 0x00198993#32,
  0xfb49e8e3#32, 0x00000413#32, 0x02000a13#32, 0x00140293#32, 0x005ad333#32, 0x00134313#32,
  0x00531313#32, 0x000083b7#32, 0x00638333#32, 0x08740393#32, 0x00539393#32, 0x00002e37#32,
  0x007e03b3#32, 0x00033e03#32, 0x01c3b023#32, 0x00833e03#32, 0x01c3b423#32, 0x01033e03#32,
  0x01c3b823#32, 0x001a5a13#32, 0x00000993#32, 0x00699293#32, 0x00008337#32, 0x005302b3#32,
  0x0002b603#32, 0x0082b683#32, 0x0102b703#32, 0x0202b783#32, 0x0282b803#32, 0x0302b883#32,
  0x00400293#32, 0x408282b3#32, 0x00829513#32, 0x01456513#32, 0x00c99313#32, 0x00656533#32,
  0x000b0593#32, 0xc1cff0ef#32, 0x00400293#32, 0x02540863#32, 0xb98ff0ef#32, 0x00599293#32,
  0x00008337#32, 0x00530333#32, 0x00a33023#32, 0x00b33423#32, 0x00c33823#32, 0x00198993#32,
  0xf949eae3#32, 0x00140413#32, 0xf45ff06f#32, 0x000012b7#32, 0x04028293#32, 0x00001337#32,
  0x08030313#32, 0x0002b383#32, 0x00733023#32, 0x0082b383#32, 0x00733423#32, 0x0102b383#32,
  0x00733823#32, 0x0182b383#32, 0x00733c23#32, 0x00013083#32, 0x00813403#32, 0x01013483#32,
  0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x05010113#32,
  0x00008067#32
]
theorem codeAt_SG_bgs_sign : CodeAt signImage 0x1bd4#64 SG_CODE_bgs_sign := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 757).take 151 = SG_CODE_bgs_sign := by decide +kernel
  exact h ▸ List.take_prefix 151 (signImage.code.drop 757)
def SG_CODE_wots_leaf_sign : List (BitVec 32) := [
  0xf9010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32,
  0x03413423#32, 0x03513823#32, 0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32,
  0x00050413#32, 0x00058493#32, 0x00060913#32, 0x00068993#32, 0x010002b7#32, 0xcb028293#32,
  0x00741313#32, 0x006282b3#32, 0x0102ba03#32, 0x0182ba83#32, 0xfffa8a93#32, 0x0702bb03#32,
  0x000012b7#32, 0x60028293#32, 0x00001337#32, 0x78030313#32, 0x0002b023#32, 0x00828293#32,
  0xfe62ece3#32, 0x00841293#32, 0x01c2e293#32, 0x00c49313#32, 0x0062e2b3#32, 0x01891313#32,
  0x0062e2b3#32, 0x00001337#32, 0x60030313#32, 0x00533023#32, 0x00000c13#32, 0x00000b93#32,
  0x000012b7#32, 0x00841313#32, 0x00536313#32, 0x00c49393#32, 0x00736333#32, 0x018b9393#32,
  0x00736333#32, 0x0062b023#32, 0x0122b423#32, 0x00003303#32, 0x00803383#32, 0x0062b823#32,
  0x0072bc23#32, 0x0202b023#32, 0x0202b423#32, 0x0202b823#32, 0x0202bc23#32, 0x00000293#32,
  0x00001537#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0x9d8ff0ef#32,
  0x00841c93#32, 0x018cec93#32, 0x00c49293#32, 0x005cecb3#32, 0x018b9293#32, 0x005cecb3#32,
  0x06098a63#32, 0x003b9293#32, 0x00001337#32, 0x50030313#32, 0x00530333#32, 0x00033883#32,
  0x000c8693#32, 0x00090713#32, 0x02000793#32, 0x00000813#32, 0xa94ff0ef#32, 0x017b02b3#32,
  0x00529293#32, 0x00002337#32, 0x00530333#32, 0x00a33023#32, 0x00b33423#32, 0x00c33823#32,
  0x003b9293#32, 0x00001337#32, 0x50030313#32, 0x00530333#32, 0x00033803#32, 0x410a88b3#32,
  0x000c8693#32, 0x00090713#32, 0x02000793#32, 0xa50ff0ef#32, 0x01c0006f#32, 0x000c8693#32,
  0x00090713#32, 0x02000793#32, 0x00000813#32, 0x000a8893#32, 0xa34ff0ef#32, 0x004b9293#32,
  0x00001337#32, 0x60830313#32, 0x00530333#32, 0x00a33023#32, 0x00367393#32, 0x03e39393#32,
  0x0075e3b3#32, 0x00733423#32, 0x00265393#32, 0x017393b3#32, 0x007c6c33#32, 0x001b8b93#32,
  0xed4be4e3#32, 0x000012b7#32, 0x60028293#32, 0x1782bc23#32, 0x00000293#32, 0x00001537#32,
  0x60050513#32, 0x18000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0x908ff0ef#32,
  0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32,
  0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32, 0x07010113#32,
  0x00008067#32
]
theorem codeAt_SG_wots_leaf_sign : CodeAt signImage 0x1e30#64 SG_CODE_wots_leaf_sign := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 908).take 145 = SG_CODE_wots_leaf_sign := by decide +kernel
  exact h ▸ List.take_prefix 145 (signImage.code.drop 908)
def SG_CODE_ht_sign : List (BitVec 32) := [
  0xf8010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32,
  0x03413423#32, 0x03513823#32, 0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32,
  0x05a13c23#32, 0x07b13023#32, 0x00000413#32, 0x010004b7#32, 0xcb048493#32, 0x00741293#32,
  0x005484b3#32, 0x0004bd83#32, 0x0604b283#32, 0x00001337#32, 0x10030313#32, 0x00033383#32,
  0x0053de33#32, 0x00100e93#32, 0x01be9eb3#32, 0xfffe8e93#32, 0x01de7933#32, 0x01b282b3#32,
  0x0053d9b3#32, 0x00040513#32, 0x00194593#32, 0x00098613#32, 0x00000693#32, 0xd31ff0ef#32,
  0x000022b7#32, 0xa0028293#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x0584b303#32,
  0x00100393#32, 0x006393b3#32, 0xfff38393#32, 0x00757b33#32, 0x000012b7#32, 0x0132b423#32,
  0x00001337#32, 0x08030313#32, 0x00033383#32, 0x0072b823#32, 0x00833383#32, 0x0072bc23#32,
  0x01033383#32, 0x0272b023#32, 0x01833383#32, 0x0272b423#32, 0x0202b823#32, 0x0202bc23#32,
  0x00841b93#32, 0x024beb93#32, 0x00c91293#32, 0x005bebb3#32, 0x00000a13#32, 0x0684ba83#32,
  0x000012b7#32, 0x018a1313#32, 0x006be333#32, 0x0062b023#32, 0x00000293#32, 0x00001537#32,
  0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0x00040513#32, 0x00100593#32,
  0x000b0613#32, 0xba0ff0ef#32, 0x00051a63#32, 0x001a0a13#32, 0xfd5a60e3#32, 0x00100513#32,
  0x1840006f#32, 0x00341293#32, 0x00001337#32, 0x0c030313#32, 0x00530333#32, 0x01433023#32,
  0x00000a13#32, 0x0084ba83#32, 0x00194293#32, 0x005a1e63#32, 0x000022b7#32, 0xa0028293#32,
  0x0002bb03#32, 0x0082bb83#32, 0x0102bc03#32, 0x0280006f#32, 0x00040513#32, 0x000a0593#32,
  0x00098613#32, 0x412a06b3#32, 0x0016b693#32, 0xc19ff0ef#32, 0x00050b13#32, 0x00058b93#32,
  0x00060c13#32, 0x00000c93#32, 0x000a0d13#32, 0x019952b3#32, 0x0012c293#32, 0x025d1c63#32,
  0x0784b303#32, 0x01930333#32, 0x00531313#32, 0x000023b7#32, 0x00730333#32, 0x000b0e13#32,
  0x000c9863#32, 0x0584be83#32, 0x01de5e33#32, 0x01de1e33#32, 0x01c33023#32, 0x01733423#32,
  0x01833823#32, 0x001d7293#32, 0x02029263#32, 0x005c9293#32, 0x00002337#32, 0xb0030313#32,
  0x00530333#32, 0x01633023#32, 0x01733423#32, 0x01833823#32, 0x09c0006f#32, 0x005c9293#32,
  0x00002337#32, 0xb0030313#32, 0x00530333#32, 0x00033603#32, 0x00833683#32, 0x01033703#32,
  0x000b0793#32, 0x000b8813#32, 0x000c0893#32, 0x001d5d13#32, 0x001c8c93#32, 0x00841513#32,
  0x02056513#32, 0x00cc9293#32, 0x00556533#32, 0x010d1293#32, 0x00556533#32, 0x00098593#32,
  0xed9fe0ef#32, 0x01bc8c63#32, 0xe59fe0ef#32, 0x00050b13#32, 0x00058b93#32, 0x00060c13#32,
  0xf35ff06f#32, 0x000012b7#32, 0x04028293#32, 0x00001337#32, 0x08030313#32, 0x0002b383#32,
  0x00733023#32, 0x0082b383#32, 0x00733423#32, 0x0102b383#32, 0x00733823#32, 0x0182b383#32,
  0x00733c23#32, 0x001a0a13#32, 0xeb5a68e3#32, 0x00140413#32, 0x00300293#32, 0xd65468e3#32,
  0x13c000ef#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32,
  0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32,
  0x05813d03#32, 0x06013d83#32, 0x08010113#32, 0x00008067#32
]
theorem codeAt_SG_ht_sign : CodeAt signImage 0x2074#64 SG_CODE_ht_sign := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1053).take 196 = SG_CODE_ht_sign := by decide +kernel
  exact h ▸ List.take_prefix 196 (signImage.code.drop 1053)

/-! ### gc-F5 sign stubs (appended at sign word 1473): `gc_tb` pre-walk top table, `gc_gx` gate hook, `gc_l3` layer 3 from the table -/
abbrev SG_PC_gc_tb : BitVec 64 := 0x2384#64
abbrev SG_PC_gc_gx : BitVec 64 := 0x244c#64
abbrev SG_PC_gc_l3 : BitVec 64 := 0x2480#64
def SG_CODE_gc_tb : List (BitVec 32) := [
  0xf8010113#32, 0x00000413#32, 0x000204b7#32, 0x00022937#32, 0x00300513#32, 0x00040593#32,
  0x00000613#32, 0x00000693#32, 0xa8dff0ef#32, 0x00541293#32, 0x012282b3#32, 0x00a2b023#32,
  0x00b2b423#32, 0x00c2b823#32, 0x00140413#32, 0x10000293#32, 0xfc5468e3#32, 0x08000993#32,
  0x00100a13#32, 0x00000a93#32, 0x01598b33#32, 0x006b1293#32, 0x009282b3#32, 0x0002b603#32,
  0x0082b683#32, 0x0102b703#32, 0x0202b783#32, 0x0282b803#32, 0x0302b883#32, 0x00ca1513#32,
  0x32056513#32, 0x010a9313#32, 0x00656533#32, 0x00000593#32, 0xdb1fe0ef#32, 0xd35fe0ef#32,
  0x005b1293#32, 0x009282b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x001a8a93#32,
  0xfb3ae4e3#32, 0x0019d993#32, 0x001a0a13#32, 0x00200293#32, 0xf859fae3#32, 0x08010113#32,
  0x000012b7#32, 0xbbdfe06f#32
]
theorem codeAt_SG_gc_tb : CodeAt signImage 0x2384#64 SG_CODE_gc_tb := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1249).take 50 = SG_CODE_gc_tb := by decide +kernel
  exact h ▸ List.take_prefix 50 (signImage.code.drop 1249)
def SG_CODE_gc_gx : List (BitVec 32) := [
  0x000012b7#32, 0x0602b383#32, 0x0243de13#32, 0x001e7e13#32, 0x005e1e13#32, 0x00020eb7#32,
  0x060e8e93#32, 0x41ce8e33#32, 0x000e3e03#32, 0x030e1e13#32, 0x01c3c3b3#32, 0x0672b023#32,
  0xeb1fe06f#32
]
theorem codeAt_SG_gc_gx : CodeAt signImage 0x244c#64 SG_CODE_gc_gx := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1299).take 13 = SG_CODE_gc_gx := by decide +kernel
  exact h ▸ List.take_prefix 13 (signImage.code.drop 1299)
def SG_CODE_gc_l3 : List (BitVec 32) := [
  0x010004b7#32, 0xcb048493#32, 0x00741293#32, 0x005484b3#32, 0x0004bd83#32, 0x0604b283#32,
  0x00001337#32, 0x10030313#32, 0x00033383#32, 0x0053de33#32, 0x00100e93#32, 0x01be9eb3#32,
  0xfffe8e93#32, 0x01de7933#32, 0x01b282b3#32, 0x0053d9b3#32, 0x00040513#32, 0x00194593#32,
  0x00098613#32, 0x00000693#32, 0x00559293#32, 0x00022337#32, 0x006282b3#32, 0x0002b503#32,
  0x0082b583#32, 0x0102b603#32, 0x000022b7#32, 0xa0028293#32, 0x00a2b023#32, 0x00b2b423#32,
  0x00c2b823#32, 0x0584b303#32, 0x00100393#32, 0x006393b3#32, 0xfff38393#32, 0x00757b33#32,
  0x000012b7#32, 0x0132b423#32, 0x00001337#32, 0x08030313#32, 0x00033383#32, 0x0072b823#32,
  0x00833383#32, 0x0072bc23#32, 0x01033383#32, 0x0272b023#32, 0x01833383#32, 0x0272b423#32,
  0x0202b823#32, 0x0202bc23#32, 0x00841b93#32, 0x024beb93#32, 0x00c91293#32, 0x005bebb3#32,
  0x00000a13#32, 0x0684ba83#32, 0x000012b7#32, 0x018a1313#32, 0x006be333#32, 0x0062b023#32,
  0x00000293#32, 0x00001537#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32,
  0x00040513#32, 0x00100593#32, 0x000b0613#32, 0xfbdfe0ef#32, 0x00051a63#32, 0x001a0a13#32,
  0xfd5a60e3#32, 0x00100513#32, 0xda1ff06f#32, 0x00341293#32, 0x00001337#32, 0x0c030313#32,
  0x00530333#32, 0x01433023#32, 0x00000a13#32, 0x00040513#32, 0x00090593#32, 0x00098613#32,
  0x00100693#32, 0x85dff0ef#32, 0x00000c93#32, 0x10000c13#32, 0x019952b3#32, 0x0012c293#32,
  0x018282b3#32, 0x00529293#32, 0x00020337#32, 0x006282b3#32, 0x0002be03#32, 0x0082be83#32,
  0x0102bf03#32, 0x000c9863#32, 0x0584bf83#32, 0x01fe5e33#32, 0x01fe1e33#32, 0x00700f93#32,
  0x01fc9663#32, 0x010e5e13#32, 0x010e1e13#32, 0x0784b303#32, 0x01930333#32, 0x00531313#32,
  0x000023b7#32, 0x00730333#32, 0x01c33023#32, 0x01d33423#32, 0x01e33823#32, 0x001c5c13#32,
  0x001c8c93#32, 0xf9bceae3#32, 0x00000513#32, 0xcf5ff06f#32
]
theorem codeAt_SG_gc_l3 : CodeAt signImage 0x2480#64 SG_CODE_gc_l3 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1312).take 118 = SG_CODE_gc_l3 := by decide +kernel
  exact h ▸ List.take_prefix 118 (signImage.code.drop 1312)

-- BEGIN gen_lean sign
/-! ### 2852 sign appended routines (wire encoder) -/
/-- `pack_sig2` (called from `SG_CODE_start[60]`): 2852-byte wire encoder (radix-155 top symbols, 48-limb tail at `ADDR_LIMBS`). -/
abbrev SG_PC_pack_sig2 : BitVec 64 := 0x2658#64
abbrev SG_PC_p2_mid_zero : BitVec 64 := 0x2684#64
abbrev SG_PC_p2_chain_loop : BitVec 64 := 0x26a4#64
abbrev SG_PC_p2_merkle_loop : BitVec 64 := 0x26f4#64
abbrev SG_PC_p2_m_uncarried : BitVec 64 := 0x2730#64
abbrev SG_PC_p2_m_carried : BitVec 64 := 0x2770#64
abbrev SG_PC_p2_m_next : BitVec 64 := 0x27dc#64
abbrev SG_PC_p2_mid_copy : BitVec 64 := 0x2800#64
abbrev SG_PC_p2_tail_zero : BitVec 64 := 0x2910#64
abbrev SG_PC_p2_grp : BitVec 64 := 0x294c#64
abbrev SG_PC_p2_tail_store : BitVec 64 := 0x2984#64
def SG_CODE_pack_sig2 : List (BitVec 32) := [
  0xfc010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32,
  0x03413423#32, 0x03513823#32, 0x000022b7#32, 0x80028293#32, 0x07028313#32, 0x0002b023#32,
  0x00828293#32, 0xfe62ece3#32, 0x05000413#32, 0x000024b7#32, 0x00000913#32, 0x08700993#32,
  0x00000a13#32, 0x00040513#32, 0x0004b583#32, 0x00800613#32, 0x83cff0ef#32, 0x00840513#32,
  0x0084ba83#32, 0x000a8593#32, 0x00700613#32, 0x828ff0ef#32, 0x000a0513#32, 0x007a9593#32,
  0x03f5d593#32, 0xfc1fe0ef#32, 0x00f40413#32, 0x02048493#32, 0x001a0a13#32, 0x00190913#32,
  0xfb396ee3#32, 0x00000913#32, 0x02a00993#32, 0x00d00a93#32, 0x00500293#32, 0x06590a63#32,
  0x00d00a93#32, 0x00f00293#32, 0x06590463#32, 0x00c00a93#32, 0x01900293#32, 0x04590e63#32,
  0x00b00a93#32, 0x02200293#32, 0x04590863#32, 0x01000a93#32, 0x02900293#32, 0x04590263#32,
  0x00040513#32, 0x0004b583#32, 0x00800613#32, 0xfb1fe0ef#32, 0x00840513#32, 0x0084ba83#32,
  0x000a8593#32, 0x00600613#32, 0xf9dfe0ef#32, 0x000a0513#32, 0x008a9593#32, 0x0385d593#32,
  0xf35fe0ef#32, 0x00e40413#32, 0x008a0a13#32, 0x0700006f#32, 0x0004b303#32, 0x0084b383#32,
  0x04000e13#32, 0x415e0e33#32, 0x01535eb3#32, 0x01c39f33#32, 0x01eeeeb3#32, 0x0153dfb3#32,
  0x03f13c23#32, 0x00040513#32, 0x000e8593#32, 0x00800613#32, 0xf4dfe0ef#32, 0x00840513#32,
  0x03813583#32, 0x00400613#32, 0xf3dfe0ef#32, 0x0084b303#32, 0x00831313#32, 0x028a8393#32,
  0x000a0513#32, 0x007355b3#32, 0xecdfe0ef#32, 0x00c40413#32, 0x01800293#32, 0x415282b3#32,
  0x005a0a33#32, 0x02048493#32, 0x00190913#32, 0xf13968e3#32, 0x000022b7#32, 0x80028293#32,
  0x00001337#32, 0xa7b30313#32, 0x00000393#32, 0x03c00e13#32, 0x00728eb3#32, 0x000ecf03#32,
  0x00730eb3#32, 0x01ee8023#32, 0x00138393#32, 0xffc3e6e3#32, 0x03c2ca83#32, 0x00001337#32,
  0x0a033383#32, 0x0a833e03#32, 0x0b033e83#32, 0x0c033503#32, 0x0c833583#32, 0x0d033603#32,
  0x0d833683#32, 0x0126da13#32, 0x01100293#32, 0x025a0a33#32, 0x01265293#32, 0x005a0a33#32,
  0x01600293#32, 0x025a0a33#32, 0x0125d293#32, 0x005a0a33#32, 0x01600293#32, 0x025a0a33#32,
  0x01255293#32, 0x005a0a33#32, 0x02e51513#32, 0x02e55513#32, 0x02e59593#32, 0x02e5d593#32,
  0x02e61613#32, 0x02e65613#32, 0x02e69693#32, 0x02e6d693#32, 0x000e8713#32, 0x00151513#32,
  0x00a76733#32, 0x01359593#32, 0x00b76733#32, 0x02561613#32, 0x00c76733#32, 0x03769293#32,
  0x00576733#32, 0x0096d793#32, 0x009a9293#32, 0x0057e7b3#32, 0x000042b7#32, 0x80028293#32,
  0x02039313#32, 0x02035313#32, 0x0062b023#32, 0x0203d313#32, 0x0062b423#32, 0x020e1313#32,
  0x02035313#32, 0x0062b823#32, 0x020e5313#32, 0x0062bc23#32, 0x02071313#32, 0x02035313#32,
  0x0262b023#32, 0x02075313#32, 0x0262b423#32, 0x02f2b823#32, 0x03828313#32, 0x18028393#32,
  0x00033023#32, 0x00830313#32, 0xfe736ce3#32, 0x000a0593#32, 0x0b000613#32, 0x0b000693#32,
  0x0b0000ef#32, 0x00060913#32, 0x00fd0537#32, 0xb5c50513#32, 0xd21fe0ef#32, 0x226769b7#32,
  0x1f198993#32, 0x02099993#32, 0x0209d993#32, 0x00000593#32, 0x00090613#32, 0xffd90693#32,
  0x080000ef#32, 0x00060913#32, 0x00098513#32, 0xcf5fe0ef#32, 0xfe0952e3#32, 0x00001437#32,
  0xab740413#32, 0x000044b7#32, 0x80048493#32, 0x00000913#32, 0x02f00993#32, 0x00040513#32,
  0x0004b583#32, 0x00400613#32, 0xd5dfe0ef#32, 0x00440413#32, 0x00848493#32, 0x00190913#32,
  0xff3962e3#32, 0x00040513#32, 0x0004b583#32, 0x00100613#32, 0xd3dfe0ef#32, 0x00013083#32,
  0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32,
  0x04010113#32, 0x00008067#32
]
theorem codeAt_SG_pack_sig2 : CodeAt signImage 0x2658#64 SG_CODE_pack_sig2 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1430).take 224 = SG_CODE_pack_sig2 := by decide +kernel
  exact h ▸ List.take_prefix 224 (signImage.code.drop 1430)
/-- `sym_horner` (leaf, called from `pack_sig2`): `a1 := a1·155^(a2-a3+1) + Σ sym_i·155^(i-a3)` over NARR symbols `a2 ≥ i ≥ a3`; returns `a2 = a3 - 1`. -/
abbrev SG_PC_sym_horner : BitVec 64 := 0x29d8#64
abbrev SG_PC_sh_loop : BitVec 64 := 0x29dc#64
def SG_CODE_sym_horner : List (BitVec 32) := [
  0x09b00e13#32, 0x00561293#32, 0x00002337#32, 0x006282b3#32, 0x08763313#32, 0x03830313#32,
  0x0082b383#32, 0x0063d3b3#32, 0x00239313#32, 0x006383b3#32, 0x0102b303#32, 0x006383b3#32,
  0x03c585b3#32, 0x007585b3#32, 0xfff60613#32, 0xfcd654e3#32, 0x00008067#32
]
theorem codeAt_SG_sym_horner : CodeAt signImage 0x29d8#64 SG_CODE_sym_horner := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1654).take 17 = SG_CODE_sym_horner := by decide +kernel
  exact h ▸ List.take_prefix 17 (signImage.code.drop 1654)
-- END gen_lean sign

/-! ### VF labels and function slices -/
abbrev VF_PC_start : BitVec 64 := 0x1000#64
abbrev VF_PC_ver_fail : BitVec 64 := 0x1094#64
abbrev VF_PC_hout_nodec : BitVec 64 := 0x10a0#64
abbrev VF_PC_hout_nodem : BitVec 64 := 0x10d8#64
abbrev VF_PC_hash_merge_c : BitVec 64 := 0x1110#64
abbrev VF_PC_hash_merge_m : BitVec 64 := 0x1150#64
abbrev VF_PC_run_chain_c : BitVec 64 := 0x11a0#64
abbrev VF_PC_run_chain_c_loop : BitVec 64 := 0x11c4#64
abbrev VF_PC_run_chain_c_done : BitVec 64 := 0x1238#64
abbrev VF_PC_unrank_shape : BitVec 64 := 0x123c#64
abbrev VF_PC_unrank_k_loop : BitVec 64 := 0x126c#64
abbrev VF_PC_unrank_hi_ok : BitVec 64 := 0x127c#64
abbrev VF_PC_unrank_d_loop : BitVec 64 := 0x1284#64
abbrev VF_PC_unrank_pick_done : BitVec 64 := 0x12a0#64
abbrev VF_PC_check_hmsg : BitVec 64 := 0x12c0#64
abbrev VF_PC_check_hmsg_fail : BitVec 64 := 0x1300#64
abbrev VF_PC_decode_hmsg : BitVec 64 := 0x1308#64
abbrev VF_PC_dec_edges_loop : BitVec 64 := 0x1370#64
abbrev VF_PC_dec_gl_hi_loop : BitVec 64 := 0x13e0#64
abbrev VF_PC_dec_gl_mid_loop : BitVec 64 := 0x1414#64
abbrev VF_PC_dec_gl_lo_loop : BitVec 64 := 0x1464#64
abbrev VF_PC_wots_eval_digest : BitVec 64 := 0x14e4#64
abbrev VF_PC_wed_extract : BitVec 64 := 0x1568#64
abbrev VF_PC_wed_lo_loop : BitVec 64 := 0x1584#64
abbrev VF_PC_wed_hi_loop : BitVec 64 := 0x15a4#64
abbrev VF_PC_wed_fail : BitVec 64 := 0x15e0#64
abbrev VF_PC_divmod_u32 : BitVec 64 := 0x15ec#64
abbrev VF_PC_divmod_loop : BitVec 64 := 0x1600#64
abbrev VF_PC_bit_get : BitVec 64 := 0x1628#64
abbrev VF_PC_load_le_bytes : BitVec 64 := 0x167c#64
abbrev VF_PC_load_le_loop : BitVec 64 := 0x168c#64
abbrev VF_PC_unpack_sig : BitVec 64 := 0x16ac#64
abbrev VF_PC_us_tail_load : BitVec 64 := 0x16e4#64
abbrev VF_PC_us_q13_grp : BitVec 64 := 0x1710#64
abbrev VF_PC_us_q13_inner : BitVec 64 := 0x1728#64
abbrev VF_PC_us_q10_inner : BitVec 64 := 0x1760#64
abbrev VF_PC_us_chk_top : BitVec 64 := 0x1790#64
abbrev VF_PC_us_mid_zero : BitVec 64 := 0x187c#64
abbrev VF_PC_us_mid_copy : BitVec 64 := 0x18a0#64
abbrev VF_PC_us_chain_loop : BitVec 64 := 0x18d0#64
abbrev VF_PC_us_merkle_loop : BitVec 64 := 0x1924#64
abbrev VF_PC_us_chk15 : BitVec 64 := 0x1938#64
abbrev VF_PC_us_chk25 : BitVec 64 := 0x1948#64
abbrev VF_PC_us_chk34 : BitVec 64 := 0x1958#64
abbrev VF_PC_us_m_uncarried : BitVec 64 := 0x1968#64
abbrev VF_PC_us_m_carried : BitVec 64 := 0x19ac#64
abbrev VF_PC_us_m_next : BitVec 64 := 0x1a24#64
abbrev VF_PC_us_invalid : BitVec 64 := 0x1a38#64
abbrev VF_PC_us_exit : BitVec 64 := 0x1a3c#64
abbrev VF_PC_bgs_verify : BitVec 64 := 0x16ac#64
abbrev VF_PC_bv_round_loop : BitVec 64 := 0x1700#64
abbrev VF_PC_bv_chk5 : BitVec 64 := 0x1740#64
abbrev VF_PC_bv_chk11 : BitVec 64 := 0x1758#64
abbrev VF_PC_bv_is_gl : BitVec 64 := 0x1774#64
abbrev VF_PC_bv_shape_done : BitVec 64 := 0x1784#64
abbrev VF_PC_bv_no_guard : BitVec 64 := 0x1810#64
abbrev VF_PC_bv_do_leaf : BitVec 64 := 0x181c#64
abbrev VF_PC_bv_climb_loop : BitVec 64 := 0x185c#64
abbrev VF_PC_bv_sib_left : BitVec 64 := 0x1978#64
abbrev VF_PC_bv_do_merge : BitVec 64 := 0x1990#64
abbrev VF_PC_bv_top5_swap : BitVec 64 := 0x1a20#64
abbrev VF_PC_bv_top5_hash : BitVec 64 := 0x1a38#64
abbrev VF_PC_bv_top_loop : BitVec 64 := 0x1a64#64
abbrev VF_PC_bv_top_swap : BitVec 64 := 0x1aa4#64
abbrev VF_PC_bv_top_hash : BitVec 64 := 0x1abc#64
abbrev VF_PC_bv_top_done : BitVec 64 := 0x1b00#64
abbrev VF_PC_ht_verify : BitVec 64 := 0x1b6c#64
abbrev VF_PC_hv_layer_loop : BitVec 64 := 0x1ba4#64
abbrev VF_PC_hv_wbuf_zero : BitVec 64 := 0x1c8c#64
abbrev VF_PC_hv_wots_loop : BitVec 64 := 0x1cd4#64
abbrev VF_PC_hv_xmss_loop : BitVec 64 := 0x1da8#64
abbrev VF_PC_hv_no_splice : BitVec 64 := 0x1dcc#64
abbrev VF_PC_hv_xmss_swap : BitVec 64 := 0x1df4#64
abbrev VF_PC_hv_xmss_hash : BitVec 64 := 0x1e0c#64
abbrev VF_PC_hv_xmss_done : BitVec 64 := 0x1e50#64
abbrev VF_PC_hv_check_pk : BitVec 64 := 0x1e90#64
abbrev VF_PC_hv_fail : BitVec 64 := 0x1eb4#64
abbrev VF_PC_hv_exit : BitVec 64 := 0x1eb8#64
/-- gc-F5: gate-carry hook after the `H_MSG` query (verify words 1193..1203). -/
abbrev VF_PC_gc_hook : BitVec 64 := 0x1ef0#64
def VF_CODE_start : List (BitVec 32) := [
  0x71d000ef#32, 0x08051863#32, 0x000012b7#32, 0x0a028293#32, 0x0002b303#32, 0x0082b383#32,
  0x0102be03#32, 0x008e1e13#32, 0x003e6e13#32, 0x00001eb7#32, 0x01ceb023#32, 0x000eb423#32,
  0x006eb823#32, 0x007ebc23#32, 0x03003303#32, 0x026eb023#32, 0x03803303#32, 0x026eb423#32,
  0x04003303#32, 0x026eb823#32, 0x04803303#32, 0x026ebc23#32, 0x00000293#32, 0x00001537#32,
  0x04000593#32, 0x00001637#32, 0x06060613#32, 0x00000073#32, 0x681000ef#32, 0x02050063#32,
  0x290000ef#32, 0x630000ef#32, 0x2ed000ef#32, 0x00051863#32, 0x00100293#32, 0x00000513#32,
  0x00000073#32, 0x00100293#32, 0x00100513#32, 0x00000073#32
]
theorem codeAt_VF_start : CodeAt verifyImage 0x1000#64 VF_CODE_start := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 0).take 40 = VF_CODE_start := by decide +kernel
  exact h ▸ List.take_prefix 40 (verifyImage.code.drop 0)
theorem codeAt_VF_hout_nodec : CodeAt verifyImage 0x10a0#64 CODE_hout_nodec := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 40).take 14 = CODE_hout_nodec := by decide +kernel
  exact h ▸ List.take_prefix 14 (verifyImage.code.drop 40)
theorem codeAt_VF_hout_nodem : CodeAt verifyImage 0x10d8#64 CODE_hout_nodem := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 54).take 14 = CODE_hout_nodem := by decide +kernel
  exact h ▸ List.take_prefix 14 (verifyImage.code.drop 54)
theorem codeAt_VF_hash_merge_c : CodeAt verifyImage 0x1110#64 CODE_hash_merge_c := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 68).take 16 = CODE_hash_merge_c := by decide +kernel
  exact h ▸ List.take_prefix 16 (verifyImage.code.drop 68)
theorem codeAt_VF_hash_merge_m : CodeAt verifyImage 0x1150#64 CODE_hash_merge_m := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 84).take 20 = CODE_hash_merge_m := by decide +kernel
  exact h ▸ List.take_prefix 20 (verifyImage.code.drop 84)
theorem codeAt_VF_run_chain_c : CodeAt verifyImage 0x11a0#64 CODE_run_chain_c := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 104).take 39 = CODE_run_chain_c := by decide +kernel
  exact h ▸ List.take_prefix 39 (verifyImage.code.drop 104)
theorem codeAt_VF_unrank_shape : CodeAt verifyImage 0x123c#64 CODE_unrank_shape := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 143).take 33 = CODE_unrank_shape := by decide +kernel
  exact h ▸ List.take_prefix 33 (verifyImage.code.drop 143)
theorem codeAt_VF_check_hmsg : CodeAt verifyImage 0x12c0#64 CODE_check_hmsg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 176).take 18 = CODE_check_hmsg := by decide +kernel
  exact h ▸ List.take_prefix 18 (verifyImage.code.drop 176)
theorem codeAt_VF_decode_hmsg : CodeAt verifyImage 0x1308#64 CODE_decode_hmsg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 194).take 119 = CODE_decode_hmsg := by decide +kernel
  exact h ▸ List.take_prefix 119 (verifyImage.code.drop 194)
theorem codeAt_VF_wots_eval_digest : CodeAt verifyImage 0x14e4#64 CODE_wots_eval_digest := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 313).take 66 = CODE_wots_eval_digest := by decide +kernel
  exact h ▸ List.take_prefix 66 (verifyImage.code.drop 313)
def VF_CODE_divmod_u32 : List (BitVec 32) := [
  0x000042b7#32, 0x97828293#32, 0x00004337#32, 0x80030313#32, 0x00000393#32, 0x0002be03#32,
  0x02039e93#32, 0x01ceeeb3#32, 0x02aedf33#32, 0x02aef3b3#32, 0x01e2b023#32, 0xff828293#32,
  0xfe62f2e3#32, 0x00038513#32, 0x00008067#32
]
theorem codeAt_VF_divmod_u32 : CodeAt verifyImage 0x15ec#64 VF_CODE_divmod_u32 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 379).take 15 = VF_CODE_divmod_u32 := by decide +kernel
  exact h ▸ List.take_prefix 15 (verifyImage.code.drop 379)
def VF_CODE_bit_get : List (BitVec 32) := [
  0x00355293#32, 0x00757313#32, 0x000023b7#32, 0x80038393#32, 0x005383b3#32, 0x0003ce03#32,
  0x0013ce83#32, 0x008e9e93#32, 0x01de6e33#32, 0x0023ce83#32, 0x010e9e93#32, 0x01de6e33#32,
  0x0033ce83#32, 0x018e9e93#32, 0x01de6e33#32, 0x006e5e33#32, 0x00100e93#32, 0x00be9eb3#32,
  0xfffe8e93#32, 0x01de7533#32, 0x00008067#32
]
theorem codeAt_VF_bit_get : CodeAt verifyImage 0x1628#64 VF_CODE_bit_get := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 394).take 21 = VF_CODE_bit_get := by decide +kernel
  exact h ▸ List.take_prefix 21 (verifyImage.code.drop 394)
def VF_CODE_load_le_bytes : List (BitVec 32) := [
  0x00050293#32, 0x00000513#32, 0x00000313#32, 0x00000393#32, 0x00728e33#32, 0x000e4e83#32,
  0x006e9eb3#32, 0x01d56533#32, 0x00830313#32, 0x00138393#32, 0xfeb3e4e3#32, 0x00008067#32
]
theorem codeAt_VF_load_le_bytes : CodeAt verifyImage 0x167c#64 VF_CODE_load_le_bytes := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 415).take 12 = VF_CODE_load_le_bytes := by decide +kernel
  exact h ▸ List.take_prefix 12 (verifyImage.code.drop 415)
def VF_CODE_unpack_sig : List (BitVec 32) := [

]
theorem codeAt_VF_unpack_sig : CodeAt verifyImage 0x16ac#64 VF_CODE_unpack_sig := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 427).take 0 = VF_CODE_unpack_sig := by decide +kernel
  exact h ▸ List.take_prefix 0 (verifyImage.code.drop 427)
def VF_CODE_bgs_verify : List (BitVec 32) := [
  0xf9010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32,
  0x03413423#32, 0x03513823#32, 0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32,
  0x05a13c23#32, 0x07b13023#32, 0x000012b7#32, 0x10028293#32, 0x0002ba03#32, 0x00000493#32,
  0x00000913#32, 0x00000993#32, 0x00b00413#32, 0x00341293#32, 0x00001337#32, 0x17030313#32,
  0x00530333#32, 0x00033a83#32, 0x00001337#32, 0x11030313#32, 0x00530333#32, 0x00033b03#32,
  0x00400b93#32, 0x00100c13#32, 0x00000f93#32, 0x00041863#32, 0x00000c13#32, 0x00000c93#32,
  0x0480006f#32, 0x00500293#32, 0x00541a63#32, 0x00200c13#32, 0x01500c93#32, 0x00100f93#32,
  0x0300006f#32, 0x00b00293#32, 0x00541c63#32, 0x00300b93#32, 0x00300c13#32, 0x02e00c93#32,
  0x00100f93#32, 0x0140006f#32, 0x00241c93#32, 0x00500293#32, 0x00546463#32, 0x001c8c93#32,
  0x080f8663#32, 0xfffc8293#32, 0x00529293#32, 0x00002337#32, 0x00530333#32, 0x00033503#32,
  0x00833583#32, 0x01033603#32, 0x010002b7#32, 0xed028293#32, 0x003c1313#32, 0x006282b3#32,
  0x017282b3#32, 0x0002c383#32, 0x00641293#32, 0x003b9313#32, 0x006282b3#32, 0x00001337#32,
  0x20030313#32, 0x006282b3#32, 0x0002b883#32, 0x41138833#32, 0x00841693#32, 0x0046e693#32,
  0x00ca9293#32, 0x0056e6b3#32, 0x014b1293#32, 0x0056e6b3#32, 0x000a0713#32, 0x01800793#32,
  0x9a5ff0ef#32, 0x00060713#32, 0x00058693#32, 0x00050613#32, 0x0100006f#32, 0x00000613#32,
  0x00000693#32, 0x00000713#32, 0x00841513#32, 0x00856513#32, 0x00ca9293#32, 0x00556533#32,
  0x014b1293#32, 0x00556533#32, 0x000a0593#32, 0x00048793#32, 0x00090813#32, 0x00098893#32,
  0x8cdff0ef#32, 0x859ff0ef#32, 0x00050493#32, 0x00058913#32, 0x00060993#32, 0x00000d13#32,
  0xfffb8d93#32, 0x41ad8db3#32, 0x01ab52b3#32, 0x01000337#32, 0xed030313#32, 0x003c1393#32,
  0x00730333#32, 0x01b30333#32, 0x00034883#32, 0x00841693#32, 0x00c6e693#32, 0x00ca9313#32,
  0x0066e6b3#32, 0x014d9313#32, 0x0066e6b3#32, 0x01729313#32, 0x0066e6b3#32, 0x00048513#32,
  0x00090593#32, 0x00098613#32, 0x000a0713#32, 0x01c00793#32, 0x00000813#32, 0x8e9ff0ef#32,
  0x00050493#32, 0x00058913#32, 0x00060993#32, 0x01bc82b3#32, 0x00529293#32, 0x00002337#32,
  0x00530333#32, 0x00033503#32, 0x00833583#32, 0x01033603#32, 0x01000337#32, 0xed030313#32,
  0x003c1393#32, 0x00730333#32, 0x01b30333#32, 0x00034383#32, 0x00641293#32, 0x003d9313#32,
  0x006282b3#32, 0x00001337#32, 0x20030313#32, 0x006282b3#32, 0x0002b883#32, 0x41138833#32,
  0x01ab52b3#32, 0x0012c293#32, 0x00841693#32, 0x00c6e693#32, 0x00ca9313#32, 0x0066e6b3#32,
  0x014d9313#32, 0x0066e6b3#32, 0x01729313#32, 0x0066e6b3#32, 0x000a0713#32, 0x01c00793#32,
  0x855ff0ef#32, 0x01ab52b3#32, 0x0012f313#32, 0x02031063#32, 0x00050793#32, 0x00058813#32,
  0x00060893#32, 0x00048613#32, 0x00090693#32, 0x00098713#32, 0x01c0006f#32, 0x00060713#32,
  0x00058693#32, 0x00050613#32, 0x00048793#32, 0x00090813#32, 0x00098893#32, 0x0012d293#32,
  0x00841513#32, 0x01056513#32, 0x00ca9313#32, 0x00656533#32, 0x014d9313#32, 0x00656533#32,
  0x01729313#32, 0x00656533#32, 0x000a0593#32, 0xf58ff0ef#32, 0xee4ff0ef#32, 0x00050493#32,
  0x00058913#32, 0x00060993#32, 0x001d0d13#32, 0xe97d66e3#32, 0xfff40413#32, 0xd20454e3#32,
  0x000012b7#32, 0x10828293#32, 0x0002ba83#32, 0x00003337#32, 0x0c030313#32, 0x00033383#32,
  0x00833e03#32, 0x01033e83#32, 0x001aff13#32, 0x020f1063#32, 0x00048613#32, 0x00090693#32,
  0x00098713#32, 0x00038793#32, 0x000e0813#32, 0x000e8893#32, 0x01c0006f#32, 0x00038613#32,
  0x000e0693#32, 0x000e8713#32, 0x00048793#32, 0x00090813#32, 0x00098893#32, 0x001ada93#32,
  0x00ca9513#32, 0x51456513#32, 0x000a0593#32, 0xec8ff0ef#32, 0xe8cff0ef#32, 0x00050493#32,
  0x00058913#32, 0x00060993#32, 0x00000413#32, 0x00500b13#32, 0x08740293#32, 0x00529293#32,
  0x00002337#32, 0x00530333#32, 0x00033383#32, 0x00833e03#32, 0x01033e83#32, 0x001aff13#32,
  0x020f1063#32, 0x00048613#32, 0x00090693#32, 0x00098713#32, 0x00038793#32, 0x000e0813#32,
  0x000e8893#32, 0x01c0006f#32, 0x00038613#32, 0x000e0693#32, 0x000e8713#32, 0x00048793#32,
  0x00090813#32, 0x00098893#32, 0x001ada93#32, 0x00400293#32, 0x408282b3#32, 0x00829513#32,
  0x01456513#32, 0x00ca9313#32, 0x00656533#32, 0x000a0593#32, 0xe74ff0ef#32, 0x00400293#32,
  0x00540e63#32, 0xdf0ff0ef#32, 0x00050493#32, 0x00058913#32, 0x00060993#32, 0x00140413#32,
  0xf76464e3#32, 0x000012b7#32, 0x04028293#32, 0x00001337#32, 0x08030313#32, 0x0002b383#32,
  0x00733023#32, 0x0082b383#32, 0x00733423#32, 0x0102b383#32, 0x00733823#32, 0x0182b383#32,
  0x00733c23#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32,
  0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32,
  0x05813d03#32, 0x06013d83#32, 0x07010113#32, 0x00008067#32
]
theorem codeAt_VF_bgs_verify : CodeAt verifyImage 0x16ac#64 VF_CODE_bgs_verify := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 427).take 304 = VF_CODE_bgs_verify := by decide +kernel
  exact h ▸ List.take_prefix 304 (verifyImage.code.drop 427)
def VF_CODE_ht_verify : List (BitVec 32) := [
  0xf9010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32,
  0x03413423#32, 0x03513823#32, 0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32,
  0x05a13c23#32, 0x00000413#32, 0x010004b7#32, 0xcb048493#32, 0x00741293#32, 0x005484b3#32,
  0x0604b283#32, 0x0004b303#32, 0x000013b7#32, 0x10038393#32, 0x0003be03#32, 0x005e5eb3#32,
  0x00100f13#32, 0x006f1f33#32, 0xffff0f13#32, 0x01eef933#32, 0x006282b3#32, 0x005e59b3#32,
  0x000012b7#32, 0x0c028293#32, 0x00341313#32, 0x006282b3#32, 0x0002b383#32, 0x00841e13#32,
  0x024e6e13#32, 0x00c91e93#32, 0x01de6e33#32, 0x01839e93#32, 0x01de6e33#32, 0x000012b7#32,
  0x01c2b023#32, 0x0132b423#32, 0x00001337#32, 0x08030313#32, 0x00033383#32, 0x0072b823#32,
  0x00833383#32, 0x0072bc23#32, 0x01033383#32, 0x0272b023#32, 0x01833383#32, 0x0272b423#32,
  0x0202b823#32, 0x0202bc23#32, 0x00000293#32, 0x00001537#32, 0x04000593#32, 0x00001637#32,
  0x04060613#32, 0x00000073#32, 0x00040513#32, 0x00000593#32, 0x00000613#32, 0x875ff0ef#32,
  0x24050063#32, 0x00058a13#32, 0x000012b7#32, 0x60028293#32, 0x00001337#32, 0x78030313#32,
  0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x00841293#32, 0x01c2e293#32, 0x00c91313#32,
  0x0062e2b3#32, 0x01899313#32, 0x0062e2b3#32, 0x00001337#32, 0x60030313#32, 0x00533023#32,
  0x0104bb03#32, 0x0184bb83#32, 0x0704bc83#32, 0x0784bd03#32, 0x00000c13#32, 0x00000a93#32,
  0x015c82b3#32, 0x00529293#32, 0x00002337#32, 0x00530333#32, 0x00033503#32, 0x00833583#32,
  0x01033603#32, 0x003a9293#32, 0x00001337#32, 0x50030313#32, 0x00530333#32, 0x00033803#32,
  0xfffb8393#32, 0x410388b3#32, 0x00841693#32, 0x0186e693#32, 0x00c91293#32, 0x0056e6b3#32,
  0x018a9293#32, 0x0056e6b3#32, 0x00098713#32, 0x02000793#32, 0xc74ff0ef#32, 0x004a9293#32,
  0x00001337#32, 0x60830313#32, 0x00530333#32, 0x00a33023#32, 0x00367393#32, 0x03e39393#32,
  0x0075e3b3#32, 0x00733423#32, 0x00265393#32, 0x015393b3#32, 0x007c6c33#32, 0x001a8a93#32,
  0xf76ae8e3#32, 0x000012b7#32, 0x60028293#32, 0x1782bc23#32, 0x00000293#32, 0x00001537#32,
  0x60050513#32, 0x18000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0xb48ff0ef#32,
  0x00050b93#32, 0x00058c13#32, 0x00060c93#32, 0x0004bb03#32, 0x00000a93#32, 0x015d02b3#32,
  0x00529293#32, 0x00002337#32, 0x00530333#32, 0x00033383#32, 0x00833e03#32, 0x01033e83#32,
  0x000a9463#32, 0x0143e3b3#32, 0x01595f33#32, 0x001f7f93#32, 0x020f9063#32, 0x000b8613#32,
  0x000c0693#32, 0x000c8713#32, 0x00038793#32, 0x000e0813#32, 0x000e8893#32, 0x01c0006f#32,
  0x00038613#32, 0x000e0693#32, 0x000e8713#32, 0x000b8793#32, 0x000c0813#32, 0x000c8893#32,
  0x001a8293#32, 0x001f5313#32, 0x00841513#32, 0x02056513#32, 0x00c29393#32, 0x00756533#32,
  0x01031393#32, 0x00756533#32, 0x00098593#32, 0xb20ff0ef#32, 0x001a8a93#32, 0x016a8c63#32,
  0xa9cff0ef#32, 0x00050b93#32, 0x00058c13#32, 0x00060c93#32, 0xf5dff06f#32, 0x00300293#32,
  0x02540e63#32, 0x000012b7#32, 0x04028293#32, 0x00001337#32, 0x08030313#32, 0x0002b383#32,
  0x00733023#32, 0x0082b383#32, 0x00733423#32, 0x0102b383#32, 0x00733823#32, 0x0182b383#32,
  0x00733c23#32, 0x00140413#32, 0xd19ff06f#32, 0xa48ff0ef#32, 0x03d61293#32, 0x0055e5b3#32,
  0x02003303#32, 0x02803383#32, 0x00651863#32, 0x00759663#32, 0x00000513#32, 0x0080006f#32,
  0x00100513#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32,
  0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32,
  0x05813d03#32, 0x07010113#32, 0x00008067#32
]
theorem codeAt_VF_ht_verify : CodeAt verifyImage 0x1b6c#64 VF_CODE_ht_verify := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 731).take 225 = VF_CODE_ht_verify := by decide +kernel
  exact h ▸ List.take_prefix 225 (verifyImage.code.drop 731)

/-- gc-F5 hook (11 insns at `0x22a4`, reached by `jal ra` from verify word 28): `c16 = w0 >>> 48`,
clear `w0` bits `48..63` in the digest buffer, OR `c16` into Merkle slot 41 `lo64` (`0x3620`), then
tail-call `check_hmsg` (which returns to word 29). -/
def VF_CODE_gc_hook : List (BitVec 32) := [
  0x000012b7#32, 0x0602b303#32, 0x03035393#32, 0x01031313#32, 0x01035313#32, 0x0662b023#32,
  0x00003e37#32, 0x600e3303#32, 0x00736333#32, 0x606e3023#32, 0xba8ff06f#32
]
theorem codeAt_VF_gc_hook : CodeAt verifyImage 0x1ef0#64 VF_CODE_gc_hook := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 956).take 11 = VF_CODE_gc_hook := by decide +kernel
  exact h ▸ List.take_prefix 11 (verifyImage.code.drop 956)

-- BEGIN gen_lean verify
/-! ### 2852 verify appended routine (wire decoder) -/
/-- `unpack_sig2` (called from `VF_CODE_start[0]`): 2852-byte wire decoder; `a0 = 1` iff the tail is non-canonical. -/
abbrev VF_PC_unpack_sig2 : BitVec 64 := 0x1f1c#64
abbrev VF_PC_u2_tail_load : BitVec 64 := 0x1f54#64
abbrev VF_PC_u2_grp : BitVec 64 := 0x1fa0#64
abbrev VF_PC_u2_inner4 : BitVec 64 := 0x1fb4#64
abbrev VF_PC_u2_inner1 : BitVec 64 := 0x1fec#64
abbrev VF_PC_u2_chk_top : BitVec 64 := 0x2020#64
abbrev VF_PC_u2_mid_zero : BitVec 64 := 0x2108#64
abbrev VF_PC_u2_mid_copy : BitVec 64 := 0x212c#64
abbrev VF_PC_u2_chain_loop : BitVec 64 := 0x215c#64
abbrev VF_PC_u2_merkle_loop : BitVec 64 := 0x21b0#64
abbrev VF_PC_u2_m_uncarried : BitVec 64 := 0x21ec#64
abbrev VF_PC_u2_m_carried : BitVec 64 := 0x2230#64
abbrev VF_PC_u2_m_next : BitVec 64 := 0x22a0#64
abbrev VF_PC_u2_sym_loop : BitVec 64 := 0x22b8#64
abbrev VF_PC_u2_invalid : BitVec 64 := 0x22f8#64
abbrev VF_PC_u2_exit : BitVec 64 := 0x22fc#64
def VF_CODE_unpack_sig2 : List (BitVec 32) := [
  0xfc010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32,
  0x03413423#32, 0x03513823#32, 0x00001437#32, 0xab740413#32, 0x000044b7#32, 0x80048493#32,
  0x00000913#32, 0x02f00993#32, 0x00040513#32, 0x00400593#32, 0xf20ff0ef#32, 0x00a4b023#32,
  0x00440413#32, 0x00848493#32, 0x00190913#32, 0xff3962e3#32, 0x00040513#32, 0x00100593#32,
  0xf00ff0ef#32, 0x00a4b023#32, 0x226769b7#32, 0x1f198993#32, 0x02099993#32, 0x0209d993#32,
  0x00000413#32, 0x02c00493#32, 0x00002937#32, 0x00098513#32, 0xe48ff0ef#32, 0x00000293#32,
  0x00400313#32, 0x09b00393#32, 0x02757e33#32, 0x02755533#32, 0x01c93823#32, 0x02090913#32,
  0x00128293#32, 0xfe62e6e3#32, 0x00140413#32, 0xfc9468e3#32, 0x00fd0537#32, 0xb5c50513#32,
  0xe10ff0ef#32, 0x00000293#32, 0x00100313#32, 0x09b00393#32, 0x02757e33#32, 0x02755533#32,
  0x01c93823#32, 0x02090913#32, 0x00128293#32, 0xfe62e6e3#32, 0x00050a13#32, 0x000042b7#32,
  0x80028293#32, 0x0302b383#32, 0x00f3d393#32, 0x03828313#32, 0x18028e13#32, 0x00033e83#32,
  0x01d3e3b3#32, 0x00830313#32, 0xffc36ae3#32, 0x2c039463#32, 0x0002b303#32, 0x0082b383#32,
  0x02039393#32, 0x00736333#32, 0x0102b383#32, 0x0182be03#32, 0x020e1e13#32, 0x01c3e3b3#32,
  0x0202be03#32, 0x0282be83#32, 0x020e9e93#32, 0x01de6e33#32, 0x0302be83#32, 0x000012b7#32,
  0x0a62b023#32, 0x0a72b423#32, 0x001e7f13#32, 0x0be2b823#32, 0x01600f93#32, 0x03fa7f33#32,
  0x03fa5a33#32, 0x012f1f13#32, 0x02de1593#32, 0x02e5d593#32, 0x00bf6f33#32, 0x0de2b023#32,
  0x01600f93#32, 0x03fa7f33#32, 0x03fa5a33#32, 0x012f1f13#32, 0x01be1593#32, 0x02e5d593#32,
  0x00bf6f33#32, 0x0de2b423#32, 0x01100f93#32, 0x03fa7f33#32, 0x03fa5a33#32, 0x012f1f13#32,
  0x009e1593#32, 0x02e5d593#32, 0x00bf6f33#32, 0x0de2b823#32, 0x012a1f13#32, 0x037e5593#32,
  0x00bf6f33#32, 0x009eda93#32, 0x1ffefe93#32, 0x009e9e93#32, 0x01df6f33#32, 0x0de2bc23#32,
  0x000022b7#32, 0x80028293#32, 0x07028313#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32,
  0x000012b7#32, 0xa7b28293#32, 0x00002337#32, 0x80030313#32, 0x00000393#32, 0x03c00e13#32,
  0x00728eb3#32, 0x000ecf03#32, 0x00730eb3#32, 0x01ee8023#32, 0x00138393#32, 0xffc3e6e3#32,
  0x03530e23#32, 0x05000413#32, 0x000024b7#32, 0x00000913#32, 0x08700993#32, 0x00000a13#32,
  0x00040513#32, 0x00800593#32, 0xd18ff0ef#32, 0x00a4b023#32, 0x00840513#32, 0x00700593#32,
  0xd08ff0ef#32, 0x00050a93#32, 0x000a0513#32, 0x00100593#32, 0xca4ff0ef#32, 0x03851513#32,
  0x00aaeab3#32, 0x0154b423#32, 0x00f40413#32, 0x02048493#32, 0x001a0a13#32, 0x00190913#32,
  0xfb396ce3#32, 0x00000913#32, 0x02a00993#32, 0x00d00a93#32, 0x00500293#32, 0x06590c63#32,
  0x00d00a93#32, 0x00f00293#32, 0x06590663#32, 0x00c00a93#32, 0x01900293#32, 0x06590063#32,
  0x00b00a93#32, 0x02200293#32, 0x04590a63#32, 0x01000a93#32, 0x02900293#32, 0x04590463#32,
  0x00040513#32, 0x00800593#32, 0xc88ff0ef#32, 0x00a4b023#32, 0x00840513#32, 0x00600593#32,
  0xc78ff0ef#32, 0x00050a93#32, 0x000a0513#32, 0x00800593#32, 0xc14ff0ef#32, 0x03051513#32,
  0x00aaeab3#32, 0x0154b423#32, 0x00e40413#32, 0x008a0a13#32, 0x0740006f#32, 0x00040513#32,
  0x00800593#32, 0xc44ff0ef#32, 0x02a13c23#32, 0x00840513#32, 0x00400593#32, 0xc34ff0ef#32,
  0x00a4b423#32, 0x000a0513#32, 0x01800293#32, 0x415285b3#32, 0xbccff0ef#32, 0x03813303#32,
  0x0084b383#32, 0x02051513#32, 0x00a3e3b3#32, 0x01531e33#32, 0x01c4b023#32, 0x04000e93#32,
  0x415e8eb3#32, 0x01d35f33#32, 0x01539fb3#32, 0x01ff6f33#32, 0x01e4b423#32, 0x00c40413#32,
  0x01800293#32, 0x415282b3#32, 0x005a0a33#32, 0x02048493#32, 0x00190913#32, 0xf13964e3#32,
  0x000024b7#32, 0x00000913#32, 0x0b100993#32, 0x0104b283#32, 0x00500313#32, 0x0262d3b3#32,
  0x0262f2b3#32, 0x0054b823#32, 0x08793e13#32, 0x038e0e13#32, 0x01c393b3#32, 0x0084be83#32,
  0x007eeeb3#32, 0x01d4b423#32, 0x02048493#32, 0x00190913#32, 0xfd3966e3#32, 0x00000513#32,
  0x0080006f#32, 0x00100513#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32,
  0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x04010113#32, 0x00008067#32
]
theorem codeAt_VF_unpack_sig2 : CodeAt verifyImage 0x1f1c#64 VF_CODE_unpack_sig2 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 967).take 257 = VF_CODE_unpack_sig2 := by decide +kernel
  exact h ▸ List.take_prefix 257 (verifyImage.code.drop 967)
-- END gen_lean verify

end ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
