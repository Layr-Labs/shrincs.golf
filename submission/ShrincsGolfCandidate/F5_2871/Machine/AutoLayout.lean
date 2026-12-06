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
abbrev ADDR_LIMBS : BitVec 64 := 0x3800#64
abbrev ADDR_ROW_A : BitVec 64 := 0x4000#64
abbrev ADDR_ROW_B : BitVec 64 := 0x6000#64
abbrev ADDR_TOP : BitVec 64 := 0x8000#64

/-! ### KG labels and function slices -/
abbrev KG_PC_start : BitVec 64 := 0x1000#64
abbrev KG_PC_kg_leaf_loop : BitVec 64 := 0x1008#64
abbrev KG_PC_kg_wots_loop : BitVec 64 := 0x1018#64
abbrev KG_PC_kg_stack_loop : BitVec 64 := 0x10c0#64
abbrev KG_PC_kg_leaf_next : BitVec 64 := 0x10dc#64
abbrev KG_PC_kg_stack_merge : BitVec 64 := 0x1100#64
abbrev KG_PC_hout_nodem : BitVec 64 := 0x1130#64
abbrev KG_PC_hout_nodec : BitVec 64 := 0x1138#64
abbrev KG_PC_hash_merge_m : BitVec 64 := 0x1170#64
abbrev KG_PC_hash64 : BitVec 64 := 0x11a0#64
abbrev KG_PC_run_chain_c : BitVec 64 := 0x11b8#64
abbrev KG_PC_run_chain_c_loop : BitVec 64 := 0x11d4#64
abbrev KG_PC_run_chain_c_done : BitVec 64 := 0x1214#64
abbrev KG_PC_gc_hnm : BitVec 64 := 0x1218#64
def KG_CODE_start : List (BitVec 32) := [
  0x001004b7#32, 0x00001a37#32, 0x31c46293#32, 0x605a3023#32, 0x00000993#32, 0x00000913#32, 0x01891393#32, 0x00746ab3#32,
  0x305ae313#32, 0x006a3023#32, 0x000a3423#32, 0x00003303#32, 0x00803383#32, 0x006a3823#32, 0x007a3c23#32, 0x020a3023#32,
  0x020a3423#32, 0x020a3823#32, 0x020a3c23#32, 0x154000ef#32, 0x0e8000ef#32, 0x318ae693#32, 0x00000713#32, 0x02000793#32,
  0x00000813#32, 0x04400893#32, 0x150000ef#32, 0x00491293#32, 0x005a0333#32, 0x60a33423#32, 0x03e61393#32, 0x0075e3b3#32,
  0x60733823#32, 0x00265393#32, 0x012393b3#32, 0x0079e9b3#32, 0x00190913#32, 0x01400293#32, 0xf85960e3#32, 0x773a3c23#32,
  0x600a0513#32, 0x00000293#32, 0x18000593#32, 0xa4050613#32, 0x00000073#32, 0x00000b93#32, 0x00c45c13#32, 0x074000ef#32,
  0x005b9293#32, 0x005a0333#32, 0x001c7293#32, 0x02029a63#32, 0x78a33023#32, 0x78b33423#32, 0x78c33823#32, 0x01440433#32,
  0xf29464e3#32, 0x02a03023#32, 0x03d61293#32, 0x0055e2b3#32, 0x02503423#32, 0x00100293#32, 0x00000513#32, 0x00000073#32,
  0x78033683#32, 0x78833703#32, 0x79033783#32, 0x001c5c13#32, 0x001b8b93#32, 0x00cb9813#32, 0x32086813#32, 0x010c1293#32,
  0x00586833#32, 0x04c000ef#32, 0x008000ef#32, 0xf95ff06f#32
]
theorem codeAt_KG_start : CodeAt keygenImage 0x1000#64 KG_CODE_start := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 0).take 76 = KG_CODE_start := by decide +kernel
  exact h ▸ List.take_prefix 76 (keygenImage.code.drop 0)
def KG_CODE_hout_nodem : List (BitVec 32) := [
  0x0e80006f#32, 0x00000013#32
]
theorem codeAt_KG_hout_nodem : CodeAt keygenImage 0x1130#64 KG_CODE_hout_nodem := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 76).take 2 = KG_CODE_hout_nodem := by decide +kernel
  exact h ▸ List.take_prefix 2 (keygenImage.code.drop 76)
def CODE_hout_nodec : List (BitVec 32) := [
  0x000012b7#32, 0x0402b503#32, 0x0482b583#32, 0x00759593#32, 0x0075d593#32, 0x0502b303#32, 0x09b00613#32, 0x02c37333#32,
  0x00500613#32, 0x02c353b3#32, 0x02c37633#32, 0x03939393#32, 0x0075e5b3#32, 0x00008067#32
]
theorem codeAt_KG_hout_nodec : CodeAt keygenImage 0x1138#64 CODE_hout_nodec := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 78).take 14 = CODE_hout_nodec := by decide +kernel
  exact h ▸ List.take_prefix 14 (keygenImage.code.drop 78)
def KG_CODE_hash_merge_m : List (BitVec 32) := [
  0x03d79393#32, 0x007763b3#32, 0x03d61e13#32, 0x01c5ee33#32, 0x010a3023#32, 0x000a3423#32, 0x00da3823#32, 0x007a3c23#32,
  0x02aa3023#32, 0x03ca3423#32, 0x020a3823#32, 0x020a3c23#32, 0x00000293#32, 0x00001537#32, 0x04000593#32, 0x04050613#32,
  0x00000073#32, 0x00008067#32
]
theorem codeAt_KG_hash_merge_m : CodeAt keygenImage 0x1170#64 KG_CODE_hash_merge_m := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 92).take 18 = KG_CODE_hash_merge_m := by decide +kernel
  exact h ▸ List.take_prefix 18 (keygenImage.code.drop 92)
def KG_CODE_run_chain_c : List (BitVec 32) := [
  0x04088e63#32, 0x00008f13#32, 0x00001fb7#32, 0x00efb423#32, 0x020fb023#32, 0x020fb423#32, 0x020fbc23#32, 0x00f81333#32,
  0x00d36333#32, 0x006fb023#32, 0x00afb823#32, 0x00bfbc23#32, 0x02cfb823#32, 0x00000293#32, 0x000f8513#32, 0x04000593#32,
  0x040f8613#32, 0x00000073#32, 0xf39ff0ef#32, 0x00180813#32, 0xfff88893#32, 0xfc0894e3#32, 0x000f0067#32, 0x00008067#32
]
theorem codeAt_KG_run_chain_c : CodeAt keygenImage 0x11b8#64 KG_CODE_run_chain_c := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 110).take 24 = KG_CODE_run_chain_c := by decide +kernel
  exact h ▸ List.take_prefix 24 (keygenImage.code.drop 110)
def CODE_gc_hnm : List (BitVec 32) := [
  0x000012b7#32, 0x0402b503#32, 0x0482b583#32, 0x00859593#32, 0x0085d593#32, 0x0502b303#32, 0x09b00613#32, 0x02c37333#32,
  0x00500613#32, 0x02c353b3#32, 0x02c37633#32, 0x03839393#32, 0x0075e5b3#32, 0x00008067#32
]
theorem codeAt_KG_gc_hnm : CodeAt keygenImage 0x1218#64 CODE_gc_hnm := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 134).take 14 = CODE_gc_hnm := by decide +kernel
  exact h ▸ List.take_prefix 14 (keygenImage.code.drop 134)

/-! ### SG labels and function slices -/
abbrev SG_PC_start : BitVec 64 := 0x1000#64
abbrev SG_PC_sg_w1 : BitVec 64 := 0x1004#64
abbrev SG_PC_sg_fts_loop : BitVec 64 := 0x1074#64
abbrev SG_PC_sg_fts_ok : BitVec 64 := 0x10a4#64
abbrev SG_PC_sg_fail : BitVec 64 := 0x10d8#64
abbrev SG_PC_hout_nodem : BitVec 64 := 0x10e4#64
abbrev SG_PC_hout_nodec : BitVec 64 := 0x10ec#64
abbrev SG_PC_hash_merge_m : BitVec 64 := 0x1124#64
abbrev SG_PC_hash_merge_c : BitVec 64 := 0x113c#64
abbrev SG_PC_hash64 : BitVec 64 := 0x1160#64
abbrev SG_PC_run_chain_c : BitVec 64 := 0x1178#64
abbrev SG_PC_run_chain_c_loop : BitVec 64 := 0x1194#64
abbrev SG_PC_run_chain_c_done : BitVec 64 := 0x11d4#64
abbrev SG_PC_unrank_shape : BitVec 64 := 0x11d8#64
abbrev SG_PC_unrank_k_loop : BitVec 64 := 0x1208#64
abbrev SG_PC_unrank_hi_ok : BitVec 64 := 0x1218#64
abbrev SG_PC_unrank_d_loop : BitVec 64 := 0x1220#64
abbrev SG_PC_unrank_pick_done : BitVec 64 := 0x123c#64
abbrev SG_PC_check_hmsg : BitVec 64 := 0x125c#64
abbrev SG_PC_decode_hmsg : BitVec 64 := 0x1294#64
abbrev SG_PC_dec_edges_loop : BitVec 64 := 0x12c8#64
abbrev SG_PC_dec_gl_loop : BitVec 64 := 0x131c#64
abbrev SG_PC_dec_gl_no_skip : BitVec 64 := 0x1338#64
abbrev SG_PC_dec_gl_no_reload : BitVec 64 := 0x1350#64
abbrev SG_PC_dec_dig : BitVec 64 := 0x1378#64
abbrev SG_PC_wots_eval_digest : BitVec 64 := 0x1384#64
abbrev SG_PC_wed_extract : BitVec 64 := 0x13fc#64
abbrev SG_PC_wed_loop : BitVec 64 := 0x1418#64
abbrev SG_PC_wed_same : BitVec 64 := 0x1420#64
abbrev SG_PC_wed_fail : BitVec 64 := 0x145c#64
abbrev SG_PC_muladd_u32_o : BitVec 64 := 0x1468#64
abbrev SG_PC_muladd_loop_o : BitVec 64 := 0x1474#64
abbrev SG_PC_bit_put_o : BitVec 64 := 0x149c#64
abbrev SG_PC_store_le_bytes : BitVec 64 := 0x14f0#64
abbrev SG_PC_store_le_loop : BitVec 64 := 0x14f4#64
abbrev SG_PC_pack_sig : BitVec 64 := 0x150c#64
abbrev SG_PC_ps_mid_zero : BitVec 64 := 0x151c#64
abbrev SG_PC_ps_chain_loop : BitVec 64 := 0x153c#64
abbrev SG_PC_ps_merkle_loop : BitVec 64 := 0x1588#64
abbrev SG_PC_ps_chk15 : BitVec 64 := 0x1598#64
abbrev SG_PC_ps_chk25 : BitVec 64 := 0x15a8#64
abbrev SG_PC_ps_chk34 : BitVec 64 := 0x15b8#64
abbrev SG_PC_ps_m_uncarried : BitVec 64 := 0x15c8#64
abbrev SG_PC_ps_m_carried : BitVec 64 := 0x1604#64
abbrev SG_PC_ps_m_next : BitVec 64 := 0x1668#64
abbrev SG_PC_ps_mid_copy : BitVec 64 := 0x1688#64
abbrev SG_PC_ps_tail_zero : BitVec 64 := 0x1768#64
abbrev SG_PC_ps_q10_pack : BitVec 64 := 0x178c#64
abbrev SG_PC_ps_q13_grp : BitVec 64 := 0x17b0#64
abbrev SG_PC_ps_q13_pack : BitVec 64 := 0x17d0#64
abbrev SG_PC_ps_tail_store : BitVec 64 := 0x180c#64
abbrev SG_PC_bgs_build_owner : BitVec 64 := 0x1838#64
abbrev SG_PC_bo_chk5 : BitVec 64 := 0x1898#64
abbrev SG_PC_bo_chk11 : BitVec 64 := 0x18b0#64
abbrev SG_PC_bo_gl : BitVec 64 := 0x18cc#64
abbrev SG_PC_bo_meta_done : BitVec 64 := 0x18dc#64
abbrev SG_PC_bo_lf_loop : BitVec 64 := 0x1908#64
abbrev SG_PC_bo_guard_full : BitVec 64 := 0x19cc#64
abbrev SG_PC_bo_no_guard : BitVec 64 := 0x19d8#64
abbrev SG_PC_bo_guard_done : BitVec 64 := 0x19e4#64
abbrev SG_PC_bo_child_zero : BitVec 64 := 0x1a20#64
abbrev SG_PC_bo_leaf_hash : BitVec 64 := 0x1a2c#64
abbrev SG_PC_bo_stack_loop : BitVec 64 := 0x1a54#64
abbrev SG_PC_bo_edge_full : BitVec 64 := 0x1b04#64
abbrev SG_PC_bo_edge_done : BitVec 64 := 0x1b0c#64
abbrev SG_PC_bo_stack_merge : BitVec 64 := 0x1b40#64
abbrev SG_PC_bo_lf_next : BitVec 64 := 0x1ba4#64
abbrev SG_PC_bo_epilogue : BitVec 64 := 0x1bbc#64
abbrev SG_PC_bgs_sign : BitVec 64 := 0x1be0#64
abbrev SG_PC_bs_round_loop : BitVec 64 := 0x1bf4#64
abbrev SG_PC_bs_not_r0 : BitVec 64 := 0x1c00#64
abbrev SG_PC_bs_ow_loop : BitVec 64 := 0x1c14#64
abbrev SG_PC_bs_top5_loop : BitVec 64 := 0x1ca0#64
abbrev SG_PC_bs_top_lvl : BitVec 64 := 0x1cfc#64
abbrev SG_PC_bs_top_pair : BitVec 64 := 0x1d44#64
abbrev SG_PC_bs_top_done : BitVec 64 := 0x1dbc#64
abbrev SG_PC_wots_leaf_sign : BitVec 64 := 0x1dcc#64
abbrev SG_PC_wl_wbuf_zero : BitVec 64 := 0x1e24#64
abbrev SG_PC_wl_loop : BitVec 64 := 0x1e58#64
abbrev SG_PC_wl_no_tap : BitVec 64 := 0x1f0c#64
abbrev SG_PC_wl_store_end : BitVec 64 := 0x1f24#64
abbrev SG_PC_ht_sign : BitVec 64 := 0x1f7c#64
abbrev SG_PC_hs_layer_loop : BitVec 64 := 0x1f88#64
abbrev SG_PC_hs_grind_loop : BitVec 64 := 0x2044#64
abbrev SG_PC_hs_grind_ok : BitVec 64 := 0x2078#64
abbrev SG_PC_hs_tree_loop : BitVec 64 := 0x2090#64
abbrev SG_PC_hs_compute_leaf : BitVec 64 := 0x20ac#64
abbrev SG_PC_hs_have_leaf : BitVec 64 := 0x20d0#64
abbrev SG_PC_hs_stack_loop : BitVec 64 := 0x20d8#64
abbrev SG_PC_hs_auth_store : BitVec 64 := 0x210c#64
abbrev SG_PC_hs_no_auth_tap : BitVec 64 := 0x2118#64
abbrev SG_PC_hs_stack_merge : BitVec 64 := 0x213c#64
abbrev SG_PC_hs_root_ready : BitVec 64 := 0x21a0#64
abbrev SG_PC_hs_tree_next : BitVec 64 := 0x21a4#64
abbrev SG_PC_hs_exit : BitVec 64 := 0x21bc#64
abbrev SG_PC_copy_hout : BitVec 64 := 0x21c8#64
abbrev SG_PC_gc_pstub : BitVec 64 := 0x21ec#64
abbrev SG_PC_gc_gx : BitVec 64 := 0x21fc#64
abbrev SG_PC_gc_l3 : BitVec 64 := 0x2230#64
abbrev SG_PC_gc_tb : BitVec 64 := 0x2408#64
abbrev SG_PC_gc_hnm : BitVec 64 := 0x24d0#64
abbrev SG_PC_muladd_u32 : BitVec 64 := 0x2508#64
abbrev SG_PC_muladd_loop : BitVec 64 := 0x251c#64
abbrev SG_PC_bit_put : BitVec 64 := 0x2544#64
abbrev SG_PC_sym_horner : BitVec 64 := 0x259c#64
abbrev SG_PC_sh_loop : BitVec 64 := 0x25a0#64
abbrev SG_PC_pack_sig2 : BitVec 64 := 0x25e0#64
abbrev SG_PC_p2_mid_zero : BitVec 64 := 0x260c#64
abbrev SG_PC_p2_chain_loop : BitVec 64 := 0x262c#64
abbrev SG_PC_p2_merkle_loop : BitVec 64 := 0x267c#64
abbrev SG_PC_p2_m_uncarried : BitVec 64 := 0x26b8#64
abbrev SG_PC_p2_m_carried : BitVec 64 := 0x26f8#64
abbrev SG_PC_p2_m_next : BitVec 64 := 0x2764#64
abbrev SG_PC_p2_mid_copy : BitVec 64 := 0x2788#64
abbrev SG_PC_p2_tail_zero : BitVec 64 := 0x2898#64
abbrev SG_PC_p2_grp : BitVec 64 := 0x28d4#64
abbrev SG_PC_p2_tail_store : BitVec 64 := 0x290c#64
def SG_CODE_start : List (BitVec 32) := [
  0x161010ef#32, 0x00200313#32, 0x0062b023#32, 0x0002b423#32, 0x01003303#32, 0x01803383#32, 0x0062b823#32, 0x0072bc23#32,
  0x03003303#32, 0x0262b023#32, 0x03803303#32, 0x0262b423#32, 0x04003303#32, 0x0262b823#32, 0x04803303#32, 0x0262bc23#32,
  0x120000ef#32, 0x84118293#32, 0x0002b403#32, 0x0082b483#32, 0x0102b903#32, 0x00197913#32, 0x00891313#32, 0x00336313#32,
  0x8061b0a3#32, 0x8001b4a3#32, 0x8091bca3#32, 0x00000993#32, 0x02000a37#32, 0x01344333#32, 0x8061b8a3#32, 0x00000293#32,
  0x00001537#32, 0x04000593#32, 0x86118613#32, 0x00000073#32, 0x16c010ef#32, 0x00051863#32, 0x00198993#32, 0xfd49ece3#32,
  0x0380006f#32, 0x01344333#32, 0x8a118293#32, 0x0062b023#32, 0x0092b423#32, 0x0122b823#32, 0x1dc000ef#32, 0x325000ef#32,
  0x6bd000ef#32, 0x00051a63#32, 0x518010ef#32, 0x00100293#32, 0x00000513#32, 0x00000073#32, 0x00100293#32, 0x00100513#32,
  0x00000073#32
]
theorem codeAt_SG_start : CodeAt signImage 0x1000#64 SG_CODE_start := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 0).take 57 = SG_CODE_start := by decide +kernel
  exact h ▸ List.take_prefix 57 (signImage.code.drop 0)
def SG_CODE_hout_nodem : List (BitVec 32) := [
  0x3ec0106f#32, 0x00000013#32
]
theorem codeAt_SG_hout_nodem : CodeAt signImage 0x10e4#64 SG_CODE_hout_nodem := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 57).take 2 = SG_CODE_hout_nodem := by decide +kernel
  exact h ▸ List.take_prefix 2 (signImage.code.drop 57)
theorem codeAt_SG_hout_nodec : CodeAt signImage 0x10ec#64 CODE_hout_nodec := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 59).take 14 = CODE_hout_nodec := by decide +kernel
  exact h ▸ List.take_prefix 14 (signImage.code.drop 59)
def SG_CODE_hash_merge_m : List (BitVec 32) := [
  0x03d71393#32, 0x0076e6b3#32, 0x03d89393#32, 0x00786833#32, 0x00000713#32, 0x00000893#32
]
theorem codeAt_SG_hash_merge_m : CodeAt signImage 0x1124#64 SG_CODE_hash_merge_m := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 73).take 6 = SG_CODE_hash_merge_m := by decide +kernel
  exact h ▸ List.take_prefix 6 (signImage.code.drop 73)
def CODE_hash_merge_c : List (BitVec 32) := [
  0x00001337#32, 0x00a33023#32, 0x00b33423#32, 0x00c33823#32, 0x00d33c23#32, 0x02f33023#32, 0x03033423#32, 0x02e33823#32,
  0x03133c23#32, 0x00000293#32, 0x00001537#32, 0x04000593#32, 0x04050613#32, 0x00000073#32, 0x00008067#32
]
theorem codeAt_SG_hash_merge_c : CodeAt signImage 0x113c#64 CODE_hash_merge_c := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 79).take 15 = CODE_hash_merge_c := by decide +kernel
  exact h ▸ List.take_prefix 15 (signImage.code.drop 79)
def SG_CODE_run_chain_c : List (BitVec 32) := [
  0x04088e63#32, 0x00008f13#32, 0x00001fb7#32, 0x00efb423#32, 0x020fb023#32, 0x020fb423#32, 0x020fbc23#32, 0x00f81333#32,
  0x00d36333#32, 0x006fb023#32, 0x00afb823#32, 0x00bfbc23#32, 0x02cfb823#32, 0x00000293#32, 0x000f8513#32, 0x04000593#32,
  0x040f8613#32, 0x00000073#32, 0xf2dff0ef#32, 0x00180813#32, 0xfff88893#32, 0xfc0894e3#32, 0x000f0067#32, 0x00008067#32
]
theorem codeAt_SG_run_chain_c : CodeAt signImage 0x1178#64 SG_CODE_run_chain_c := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 94).take 24 = SG_CODE_run_chain_c := by decide +kernel
  exact h ▸ List.take_prefix 24 (signImage.code.drop 94)
def CODE_unrank_shape : List (BitVec 32) := [
  0x010002b7#32, 0xed028293#32, 0x00351313#32, 0x006282b3#32, 0x0052c683#32, 0x0062c703#32, 0x0072c303#32, 0x00431313#32,
  0x010007b7#32, 0xef078793#32, 0x006787b3#32, 0x00000813#32, 0x01028333#32, 0x00034383#32, 0x00e3e463#32, 0x00070393#32,
  0x00000e13#32, 0x02038063#32, 0x41c70eb3#32, 0x01d78eb3#32, 0x000ecf03#32, 0x01e5e863#32, 0x41e585b3#32, 0x001e0e13#32,
  0xfe7e64e3#32, 0x00381e93#32, 0x01d60eb3#32, 0x01ceb023#32, 0x41c70733#32, 0x01078793#32, 0x00180813#32, 0xfad86ae3#32,
  0x00008067#32
]
theorem codeAt_SG_unrank_shape : CodeAt signImage 0x11d8#64 CODE_unrank_shape := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 118).take 33 = CODE_unrank_shape := by decide +kernel
  exact h ▸ List.take_prefix 33 (signImage.code.drop 118)
def CODE_check_hmsg : List (BitVec 32) := [
  0x000012b7#32, 0x01000337#32, 0x0602b383#32, 0x0253d393#32, 0x6873b513#32, 0x0702b383#32, 0xeb033e03#32, 0x01c3b3b3#32,
  0x00757533#32, 0x0782b383#32, 0xec033e03#32, 0x01c3b3b3#32, 0x00757533#32, 0x00008067#32
]
theorem codeAt_SG_check_hmsg : CodeAt signImage 0x125c#64 CODE_check_hmsg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 151).take 14 = CODE_check_hmsg := by decide +kernel
  exact h ▸ List.take_prefix 14 (signImage.code.drop 151)
def CODE_decode_hmsg : List (BitVec 32) := [
  0x00008213#32, 0x000012b7#32, 0x0602b303#32, 0x01b31313#32, 0x01b35313#32, 0x1062b023#32, 0x0682b303#32, 0x02f35e13#32,
  0x03fe7e13#32, 0x11c2b423#32, 0x17c2b823#32, 0x11028e93#32, 0x16828513#32, 0x00f37593#32, 0x00beb023#32, 0x00fe7e13#32,
  0x004e1e13#32, 0x00be6e33#32, 0x07ceb423#32, 0x00435313#32, 0x008e8e93#32, 0xfeae90e3#32, 0x00737593#32, 0x00beb023#32,
  0x01000337#32, 0x0702b883#32, 0xeb833383#32, 0x0278f8b3#32, 0x10600393#32, 0x00000513#32, 0x20028613#32, 0x068000ef#32,
  0x00100513#32, 0x04060613#32, 0x09100393#32, 0x058000ef#32, 0x04060613#32, 0x000012b7#32, 0x34028313#32, 0x00661463#32,
  0x04060613#32, 0x40028313#32, 0x00661a63#32, 0x0782b883#32, 0x01000337#32, 0xec833383#32, 0x0278f8b3#32, 0x4c028313#32,
  0xfc6614e3#32, 0x3eb00393#32, 0x00200513#32, 0xe8060613#32, 0x014000ef#32, 0x1af00393#32, 0x00300513#32, 0x18060613#32,
  0x00020093#32, 0x0278f5b3#32, 0x0278d8b3#32, 0xe59ff06f#32
]
theorem codeAt_SG_decode_hmsg : CodeAt signImage 0x1294#64 CODE_decode_hmsg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 165).take 60 = CODE_decode_hmsg := by decide +kernel
  exact h ▸ List.take_prefix 60 (signImage.code.drop 165)
def SG_CODE_wots_eval_digest : List (BitVec 32) := [
  0x8411be03#32, 0x8491be83#32, 0x003e9e93#32, 0x003ede93#32, 0x8511b303#32, 0x8591b383#32, 0x00500f13#32, 0x03e37333#32,
  0x03e3f3b3#32, 0x00730333#32, 0x03e37333#32, 0x03d31313#32, 0x006eeeb3#32, 0x010002b7#32, 0x00751313#32, 0x006282b3#32,
  0xce02b303#32, 0x026e5f33#32, 0x026e7e33#32, 0xcf02b383#32, 0x087f7463#32, 0xce82b303#32, 0x026edfb3#32, 0x026efeb3#32,
  0xcf82b683#32, 0x06dffa63#32, 0x03f38733#32, 0x01e70733#32, 0x00058463#32, 0x06c71263#32, 0xcc82b783#32, 0xcd02b803#32,
  0xcd82b883#32, 0x010888b3#32, 0xd0118f13#32, 0x00000f93#32, 0x00000693#32, 0x01069463#32, 0x000e8e13#32, 0x02fe7333#32,
  0x02fe5e33#32, 0x006f3023#32, 0x006f8fb3#32, 0x008f0f13#32, 0x00168693#32, 0xff16e0e3#32, 0xd002b303#32, 0x01f36e63#32,
  0x41f303b3#32, 0x00f3fa63#32, 0x007f3023#32, 0x00100513#32, 0x00070593#32, 0x00008067#32, 0x00000513#32, 0x00000593#32,
  0x00008067#32
]
theorem codeAt_SG_wots_eval_digest : CodeAt signImage 0x1384#64 SG_CODE_wots_eval_digest := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 225).take 57 = SG_CODE_wots_eval_digest := by decide +kernel
  exact h ▸ List.take_prefix 57 (signImage.code.drop 225)
def SG_CODE_muladd_u32_o : List (BitVec 32) := [
  0x10118293#32, 0x1a118313#32, 0x00058393#32, 0x0002be03#32, 0x02ae0eb3#32, 0x007e8eb3#32, 0x020e9f13#32, 0x020f5f13#32,
  0x020ed393#32, 0x01e2b023#32, 0x00828293#32, 0xfe62e0e3#32, 0x00008067#32
]
theorem codeAt_SG_muladd_u32_o : CodeAt signImage 0x1468#64 SG_CODE_muladd_u32_o := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 282).take 13 = SG_CODE_muladd_u32_o := by decide +kernel
  exact h ▸ List.take_prefix 13 (signImage.code.drop 282)
def SG_CODE_bit_put_o : List (BitVec 32) := [
  0x00355293#32, 0x00757313#32, 0x00118393#32, 0x005383b3#32, 0x00659e33#32, 0x0003ce83#32, 0x01ceeeb3#32, 0x01d38023#32,
  0x008e5e13#32, 0x0013ce83#32, 0x01ceeeb3#32, 0x01d380a3#32, 0x008e5e13#32, 0x0023ce83#32, 0x01ceeeb3#32, 0x01d38123#32,
  0x008e5e13#32, 0x0033ce83#32, 0x01ceeeb3#32, 0x01d381a3#32, 0x00008067#32
]
theorem codeAt_SG_bit_put_o : CodeAt signImage 0x149c#64 SG_CODE_bit_put_o := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 295).take 21 = SG_CODE_bit_put_o := by decide +kernel
  exact h ▸ List.take_prefix 21 (signImage.code.drop 295)
def SG_CODE_store_le_bytes : List (BitVec 32) := [
  0x00000293#32, 0x00550333#32, 0x00b30023#32, 0x0085d593#32, 0x00128293#32, 0xfec2e8e3#32, 0x00008067#32
]
theorem codeAt_SG_store_le_bytes : CodeAt signImage 0x14f0#64 SG_CODE_store_le_bytes := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 316).take 7 = SG_CODE_store_le_bytes := by decide +kernel
  exact h ▸ List.take_prefix 7 (signImage.code.drop 316)
def SG_CODE_pack_sig : List (BitVec 32) := [
  0xfc010113#32, 0x00113023#32, 0x00118293#32, 0x0c118313#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x05000413#32,
  0x000024b7#32, 0x00000913#32, 0x08700993#32, 0x00000a13#32, 0x00040513#32, 0x0004b583#32, 0x00800613#32, 0xfa9ff0ef#32,
  0x00840513#32, 0x0084ba83#32, 0x000a8593#32, 0x00700613#32, 0xf95ff0ef#32, 0x000a0513#32, 0x038ad593#32, 0x7dd000ef#32,
  0x00f40413#32, 0x02048493#32, 0x006a0a13#32, 0x00190913#32, 0xfd3960e3#32, 0x00000913#32, 0x02a00993#32, 0x00000a93#32,
  0x00500293#32, 0x00591663#32, 0x00d00a93#32, 0x0700006f#32, 0x00f00293#32, 0x00591663#32, 0x00d00a93#32, 0x0600006f#32,
  0x01900293#32, 0x00591663#32, 0x00c00a93#32, 0x0500006f#32, 0x02200293#32, 0x425916e3#32, 0x00b00a93#32, 0x0400006f#32,
  0x00040513#32, 0x0004b583#32, 0x00800613#32, 0xf19ff0ef#32, 0x00840513#32, 0x0084ba83#32, 0x000a8593#32, 0x00600613#32,
  0xf05ff0ef#32, 0x000a0513#32, 0x030ad593#32, 0x74d000ef#32, 0x00e40413#32, 0x00da0a13#32, 0x0680006f#32, 0x0004b303#32,
  0x0084b383#32, 0x04000e13#32, 0x415e0e33#32, 0x01535eb3#32, 0x01c39f33#32, 0x01eeeeb3#32, 0x0153dfb3#32, 0x03f13c23#32,
  0x00040513#32, 0x000e8593#32, 0x00800613#32, 0xeb9ff0ef#32, 0x00840513#32, 0x03813583#32, 0x00400613#32, 0xea9ff0ef#32,
  0x000a0513#32, 0x03813583#32, 0x0205d593#32, 0x6ed000ef#32, 0x00c40413#32, 0x01d00293#32, 0x415282b3#32, 0x005a0a33#32,
  0x02048493#32, 0x00190913#32, 0xf1396ae3#32, 0x00118293#32, 0x00001337#32, 0xa7b30313#32, 0x00000393#32, 0x0aa00e13#32,
  0x00728eb3#32, 0x000ecf03#32, 0x00730eb3#32, 0x01ee8023#32, 0x00138393#32, 0xffc3e6e3#32, 0x0a82b283#32, 0x0102d293#32,
  0x8a118313#32, 0x00033383#32, 0x00833e03#32, 0x01033e83#32, 0x02033503#32, 0x02833583#32, 0x03033603#32, 0x03833683#32,
  0x01455a13#32, 0x00b39f13#32, 0x005f6f33#32, 0x0353df93#32, 0x00be1713#32, 0x00efefb3#32, 0x035e5713#32, 0x00be9793#32,
  0x00f76733#32, 0x02c51793#32, 0x0207d793#32, 0x00f76733#32, 0x02c59793#32, 0x00c7d793#32, 0x00f76733#32, 0x03461793#32,
  0x00f76733#32, 0x00c65793#32, 0x00a69813#32, 0x0107e7b3#32, 0x10118293#32, 0x020f1313#32, 0x02035313#32, 0x0062b023#32,
  0x020f5313#32, 0x0062b423#32, 0x020f9313#32, 0x02035313#32, 0x0062b823#32, 0x020fd313#32, 0x0062bc23#32, 0x02071313#32,
  0x02035313#32, 0x0262b023#32, 0x02075313#32, 0x0262b423#32, 0x02f2b823#32, 0x13918313#32, 0x1a118393#32, 0x00033023#32,
  0x00830313#32, 0xfe736ce3#32, 0x0145d593#32, 0x000032b7#32, 0x62028293#32, 0x0142b823#32, 0xf0028313#32, 0x00500393#32,
  0x027585b3#32, 0x0102be03#32, 0x01c585b3#32, 0xfe028293#32, 0xfe62f8e3#32, 0x00950537#32, 0x2f950513#32, 0x561000ef#32,
  0x00c00413#32, 0x00d00293#32, 0x02540333#32, 0x00531393#32, 0x00002e37#32, 0x007e0333#32, 0x18030293#32, 0x00000593#32,
  0x00500393#32, 0x027585b3#32, 0x0102be03#32, 0x01c585b3#32, 0xfe028293#32, 0xfe62f8e3#32, 0x48c27537#32, 0x39550513#32,
  0x51d000ef#32, 0xfff40413#32, 0xfa045ee3#32, 0x00001437#32, 0xb2540413#32, 0x10118493#32, 0x00000913#32, 0x01400993#32,
  0x00040513#32, 0x0004b583#32, 0x00400613#32, 0xcd9ff0ef#32, 0x00440413#32, 0x00848493#32, 0x00190913#32, 0xff3962e3#32,
  0x00013083#32, 0x04010113#32, 0x00008067#32
]
theorem codeAt_SG_pack_sig : CodeAt signImage 0x150c#64 SG_CODE_pack_sig := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 323).take 203 = SG_CODE_pack_sig := by decide +kernel
  exact h ▸ List.take_prefix 203 (signImage.code.drop 323)
def SG_CODE_bgs_build_owner : List (BitVec 32) := [
  0xf7010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x00050413#32, 0x00c59493#32, 0x00851293#32, 0x0054e4b3#32, 0x00060913#32, 0x00068993#32, 0x90118293#32, 0x0002ba03#32,
  0x00400a93#32, 0x01000b37#32, 0xed8b0b13#32, 0x00000293#32, 0x00041863#32, 0xff8b0b13#32, 0x00000313#32, 0x0480006f#32,
  0x00500393#32, 0x00741a63#32, 0x008b0b13#32, 0x00100293#32, 0x01500313#32, 0x0300006f#32, 0x00b00393#32, 0x00741c63#32,
  0x00300a93#32, 0x010b0b13#32, 0x00100293#32, 0x02e00313#32, 0x0140006f#32, 0x00241313#32, 0x00500393#32, 0x00746463#32,
  0x00130313#32, 0x06513423#32, 0x06613823#32, 0x00341393#32, 0x91118e13#32, 0x007e0e33#32, 0x000e3e03#32, 0x07c13c23#32,
  0x00100393#32, 0x015393b3#32, 0x08713023#32, 0x00000b93#32, 0x06813283#32, 0x0c028663#32, 0x0014e313#32, 0x014b9393#32,
  0x00736333#32, 0x8061b0a3#32, 0x8141b4a3#32, 0x00003303#32, 0x00803383#32, 0x8061b8a3#32, 0x8071bca3#32, 0x8201b0a3#32,
  0x8201b4a3#32, 0x8201b8a3#32, 0x8201bca3#32, 0x81dff0ef#32, 0xfa4ff0ef#32, 0x015b02b3#32, 0x0002c383#32, 0x0044e693#32,
  0x014b9293#32, 0x0056e6b3#32, 0x000a0713#32, 0x01800793#32, 0x00000813#32, 0x06098063#32, 0x07813283#32, 0x045b9c63#32,
  0x00641293#32, 0x003a9313#32, 0x006282b3#32, 0xa0118313#32, 0x006282b3#32, 0x0002be03#32, 0x41c38eb3#32, 0x000e8893#32,
  0xfe0ff0ef#32, 0x07013283#32, 0xfff28293#32, 0x00529293#32, 0x00002337#32, 0x00530333#32, 0x00a33023#32, 0x00b33423#32,
  0x00c33823#32, 0x000e8813#32, 0x000e0893#32, 0xfb4ff0ef#32, 0x01c0006f#32, 0x00038893#32, 0xfa8ff0ef#32, 0x0100006f#32,
  0x00000513#32, 0x00000593#32, 0x00000613#32, 0x00060713#32, 0x00058693#32, 0x00050613#32, 0x00b00293#32, 0x02540663#32,
  0x00c4d293#32, 0x00f2f293#32, 0x00429293#32, 0x017282b3#32, 0x00529293#32, 0x005902b3#32, 0x0002b783#32, 0x0082b803#32,
  0x0102b883#32, 0x0100006f#32, 0x00000793#32, 0x00000813#32, 0x00000893#32, 0x0084e513#32, 0x014b9293#32, 0x00556533#32,
  0x000a0593#32, 0xf00ff0ef#32, 0xeacff0ef#32, 0x00050c13#32, 0x00058c93#32, 0x00060d13#32, 0x00000d93#32, 0xfffa8f13#32,
  0x41bf0f33#32, 0x01bbdfb3#32, 0x01eb02b3#32, 0x0002c383#32, 0x00c4e693#32, 0x014f1293#32, 0x0056e6b3#32, 0x017f9293#32,
  0x0056e6b3#32, 0x000c0513#32, 0x000c8593#32, 0x000d0613#32, 0x000a0713#32, 0x01c00793#32, 0x00000813#32, 0x06098863#32,
  0x07813283#32, 0x01b2d2b3#32, 0x0012c293#32, 0x065f9063#32, 0x00641293#32, 0x003f1313#32, 0x006282b3#32, 0xa0118313#32,
  0x006282b3#32, 0x0002be03#32, 0x41c38eb3#32, 0x000e8893#32, 0xeb0ff0ef#32, 0xfffa8f13#32, 0x41bf0f33#32, 0x07013283#32,
  0x01e282b3#32, 0x00529293#32, 0x00002337#32, 0x00530333#32, 0x00a33023#32, 0x00b33423#32, 0x00c33823#32, 0x000e8813#32,
  0x000e0893#32, 0xe7cff0ef#32, 0x00c0006f#32, 0x00038893#32, 0xe70ff0ef#32, 0x00050c13#32, 0x00058c93#32, 0x00060d13#32,
  0x01bbdfb3#32, 0x001ff293#32, 0x02029063#32, 0x005d9293#32, 0x50118313#32, 0x00530333#32, 0x01833023#32, 0x01933423#32,
  0x01a33823#32, 0x0680006f#32, 0x005d9293#32, 0x50118313#32, 0x00530333#32, 0x00033603#32, 0x00833683#32, 0x01033703#32,
  0x000c0793#32, 0x000c8813#32, 0x000d0893#32, 0xfffa8f13#32, 0x41bf0f33#32, 0x001fdf93#32, 0x0104e513#32, 0x014f1293#32,
  0x00556533#32, 0x017f9293#32, 0x00556533#32, 0x000a0593#32, 0xdb4ff0ef#32, 0xd60ff0ef#32, 0x00050c13#32, 0x00058c93#32,
  0x00060d13#32, 0x001d8d93#32, 0xeb5deae3#32, 0x001b8b93#32, 0x08013283#32, 0xd45beee3#32, 0x000c0513#32, 0x000c8593#32,
  0x000d0613#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32,
  0x09010113#32, 0x00008067#32
]
theorem codeAt_SG_bgs_build_owner : CodeAt signImage 0x1838#64 SG_CODE_bgs_build_owner := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 526).take 234 = SG_CODE_bgs_build_owner := by decide +kernel
  exact h ▸ List.take_prefix 234 (signImage.code.drop 526)
def SG_CODE_bgs_sign : List (BitVec 32) := [
  0xfb010113#32, 0x00113023#32, 0x00b00413#32, 0x000044b7#32, 0x00006937#32, 0x10000a13#32, 0x00041463#32, 0x04000a13#32,
  0x00341293#32, 0x97118313#32, 0x00530333#32, 0x00033a83#32, 0x00000993#32, 0x00040513#32, 0x00098593#32, 0x00090613#32,
  0x415986b3#32, 0x0016b693#32, 0xc11ff0ef#32, 0x00599293#32, 0x005482b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32,
  0x00198993#32, 0xfd49e8e3#32, 0x00048293#32, 0x00090493#32, 0x00028913#32, 0xfff40413#32, 0xf8045ee3#32, 0x90118293#32,
  0x0002bb03#32, 0x90918293#32, 0x0002ba83#32, 0x001ac293#32, 0x00529293#32, 0x005902b3#32, 0x00003337#32, 0x0c030313#32,
  0x0002b383#32, 0x00733023#32, 0x0082b383#32, 0x00733423#32, 0x0102b383#32, 0x00733823#32, 0x00000993#32, 0x02000a13#32,
  0x00699293#32, 0x005902b3#32, 0x0002b603#32, 0x0082b683#32, 0x0102b703#32, 0x0202b783#32, 0x0282b803#32, 0x0302b883#32,
  0x00c99513#32, 0x51456513#32, 0x000b0593#32, 0xc70ff0ef#32, 0xc14ff0ef#32, 0x00599293#32, 0x00008337#32, 0x00530333#32,
  0x00a33023#32, 0x00b33423#32, 0x00c33823#32, 0x00198993#32, 0xfb49e8e3#32, 0x00000413#32, 0x02000a13#32, 0x00140293#32,
  0x005ad333#32, 0x00134313#32, 0x00531313#32, 0x000083b7#32, 0x00638333#32, 0x08740393#32, 0x00539393#32, 0x00002e37#32,
  0x007e03b3#32, 0x00033e03#32, 0x01c3b023#32, 0x00833e03#32, 0x01c3b423#32, 0x01033e03#32, 0x01c3b823#32, 0x001a5a13#32,
  0x00000993#32, 0x00699293#32, 0x00008337#32, 0x005302b3#32, 0x0002b603#32, 0x0082b683#32, 0x0102b703#32, 0x0202b783#32,
  0x0282b803#32, 0x0302b883#32, 0x00400293#32, 0x408282b3#32, 0x00829513#32, 0x01456513#32, 0x00c99313#32, 0x00656533#32,
  0x000b0593#32, 0xba0ff0ef#32, 0x00400293#32, 0x02540863#32, 0xb54ff0ef#32, 0x00599293#32, 0x00008337#32, 0x00530333#32,
  0x00a33023#32, 0x00b33423#32, 0x00c33823#32, 0x00198993#32, 0xf949eae3#32, 0x00140413#32, 0xf45ff06f#32, 0x40c000ef#32,
  0x00013083#32, 0x05010113#32, 0x00008067#32
]
theorem codeAt_SG_bgs_sign : CodeAt signImage 0x1be0#64 SG_CODE_bgs_sign := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 760).take 123 = SG_CODE_bgs_sign := by decide +kernel
  exact h ▸ List.take_prefix 123 (signImage.code.drop 760)
def SG_CODE_wots_leaf_sign : List (BitVec 32) := [
  0xf7010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x00050413#32, 0x00058493#32, 0x00060913#32, 0x00068993#32, 0x010002b7#32, 0xcb028293#32, 0x00741313#32, 0x006282b3#32,
  0x0102ba03#32, 0x0182ba83#32, 0xfffa8a93#32, 0x0702bb03#32, 0xe0118293#32, 0xf8118313#32, 0x0002b023#32, 0x00828293#32,
  0xfe62ece3#32, 0x00841213#32, 0x00c49313#32, 0x00626233#32, 0x01c26293#32, 0x01891313#32, 0x0062e2b3#32, 0xe0118313#32,
  0x00533023#32, 0x00000c13#32, 0x00000b93#32, 0x00526313#32, 0x018b9393#32, 0x00736333#32, 0x8061b0a3#32, 0x8121b4a3#32,
  0x00003303#32, 0x00803383#32, 0x8061b8a3#32, 0x8071bca3#32, 0x8201b0a3#32, 0x8201b4a3#32, 0x8201b8a3#32, 0x8201bca3#32,
  0xad4ff0ef#32, 0xa5cff0ef#32, 0x01826c93#32, 0x018b9293#32, 0x005cecb3#32, 0x06098663#32, 0x003b9293#32, 0xd0118313#32,
  0x00530333#32, 0x00033883#32, 0x000c8693#32, 0x00090713#32, 0x02000793#32, 0x00000813#32, 0xab4ff0ef#32, 0x017b02b3#32,
  0x00529293#32, 0x00002337#32, 0x00530333#32, 0x00a33023#32, 0x00b33423#32, 0x00c33823#32, 0x003b9293#32, 0xd0118313#32,
  0x00530333#32, 0x00033803#32, 0x410a88b3#32, 0x000c8693#32, 0x00090713#32, 0x02000793#32, 0xa74ff0ef#32, 0x01c0006f#32,
  0x000c8693#32, 0x00090713#32, 0x02000793#32, 0x00000813#32, 0x000a8893#32, 0xa58ff0ef#32, 0x004b9293#32, 0xe0918313#32,
  0x00530333#32, 0x00a33023#32, 0x00367393#32, 0x03e39393#32, 0x0075e3b3#32, 0x00733423#32, 0x00265393#32, 0x017393b3#32,
  0x007c6c33#32, 0x001b8b93#32, 0xf14be2e3#32, 0xe0118293#32, 0x1782bc23#32, 0x00000293#32, 0xe0118513#32, 0x18000593#32,
  0x84118613#32, 0x00000073#32, 0x970ff0ef#32, 0xc45ff06f#32
]
theorem codeAt_SG_wots_leaf_sign : CodeAt signImage 0x1dcc#64 SG_CODE_wots_leaf_sign := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 883).take 108 = SG_CODE_wots_leaf_sign := by decide +kernel
  exact h ▸ List.take_prefix 108 (signImage.code.drop 883)
def SG_CODE_ht_sign : List (BitVec 32) := [
  0xf8010113#32, 0x00113023#32, 0x00000413#32, 0x010004b7#32, 0xcb048493#32, 0x00741293#32, 0x005484b3#32, 0x0004bd83#32,
  0x0604b283#32, 0x90118313#32, 0x00033383#32, 0x0053de33#32, 0x00100e93#32, 0x01be9eb3#32, 0xfffe8e93#32, 0x01de7933#32,
  0x01b282b3#32, 0x0053d9b3#32, 0x00040513#32, 0x00194593#32, 0x00098613#32, 0x00000693#32, 0xdf9ff0ef#32, 0x20118293#32,
  0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x0584b303#32, 0x00100393#32, 0x006393b3#32, 0xfff38393#32, 0x00757b33#32,
  0x8131b4a3#32, 0x88118313#32, 0x00033383#32, 0x8071b8a3#32, 0x00833383#32, 0x8071bca3#32, 0x01033383#32, 0x8271b0a3#32,
  0x01833383#32, 0x8271b4a3#32, 0x8201b8a3#32, 0x8201bca3#32, 0x00841b93#32, 0x024beb93#32, 0x00c91293#32, 0x005bebb3#32,
  0x00000a13#32, 0x0684ba83#32, 0x018a1313#32, 0x006be333#32, 0x8061b0a3#32, 0x910ff0ef#32, 0x00040513#32, 0x00100593#32,
  0x000b0613#32, 0xb24ff0ef#32, 0x00051a63#32, 0x001a0a13#32, 0xfd5a6ce3#32, 0x00100513#32, 0x1480006f#32, 0x00341293#32,
  0x8c118313#32, 0x00530333#32, 0x01433023#32, 0x00000a13#32, 0x0084ba83#32, 0x00194293#32, 0x005a1c63#32, 0x20118293#32,
  0x0002bb03#32, 0x0082bb83#32, 0x0102bc03#32, 0x0280006f#32, 0x00040513#32, 0x000a0593#32, 0x00098613#32, 0x412a06b3#32,
  0x0016b693#32, 0xd0dff0ef#32, 0x00050b13#32, 0x00058b93#32, 0x00060c13#32, 0x00000c93#32, 0x000a0d13#32, 0x019952b3#32,
  0x0012c293#32, 0x025d1c63#32, 0x0784b303#32, 0x01930333#32, 0x00531313#32, 0x000023b7#32, 0x00730333#32, 0x000b0e13#32,
  0x000c9863#32, 0x0584be83#32, 0x01de5e33#32, 0x01de1e33#32, 0x01c33023#32, 0x01733423#32, 0x01833823#32, 0x001d7293#32,
  0x02029063#32, 0x005c9293#32, 0x30118313#32, 0x00530333#32, 0x01633023#32, 0x01733423#32, 0x01833823#32, 0x06c0006f#32,
  0x005c9293#32, 0x30118313#32, 0x00530333#32, 0x00033603#32, 0x00833683#32, 0x01033703#32, 0x000b0793#32, 0x000b8813#32,
  0x000c0893#32, 0x001d5d13#32, 0x001c8c93#32, 0x00841513#32, 0x02056513#32, 0x00cc9293#32, 0x00556533#32, 0x010d1293#32,
  0x00556533#32, 0x00098593#32, 0xfa1fe0ef#32, 0x01bc8c63#32, 0xf59fe0ef#32, 0x00050b13#32, 0x00058b93#32, 0x00060c13#32,
  0xf3dff06f#32, 0x028000ef#32, 0x001a0a13#32, 0xef5a64e3#32, 0x00140413#32, 0x00300293#32, 0xdc546ae3#32, 0x078000ef#32,
  0x00013083#32, 0x08010113#32, 0x00008067#32
]
theorem codeAt_SG_ht_sign : CodeAt signImage 0x1f7c#64 SG_CODE_ht_sign := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 991).take 147 = SG_CODE_ht_sign := by decide +kernel
  exact h ▸ List.take_prefix 147 (signImage.code.drop 991)
def CODE_copy_hout : List (BitVec 32) := [
  0x8411b383#32, 0x8871b0a3#32, 0x8491b383#32, 0x8871b4a3#32, 0x8511b383#32, 0x8871b8a3#32, 0x8591b383#32, 0x8871bca3#32,
  0x00008067#32
]
theorem codeAt_SG_copy_hout : CodeAt signImage 0x21c8#64 CODE_copy_hout := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1138).take 9 = CODE_copy_hout := by decide +kernel
  exact h ▸ List.take_prefix 9 (signImage.code.drop 1138)
def SG_CODE_gc_pstub : List (BitVec 32) := [
  0x02900293#32, 0xbc591e63#32, 0x01000a93#32, 0xc10ff06f#32
]
theorem codeAt_SG_gc_pstub : CodeAt signImage 0x21ec#64 SG_CODE_gc_pstub := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1147).take 4 = SG_CODE_gc_pstub := by decide +kernel
  exact h ▸ List.take_prefix 4 (signImage.code.drop 1147)
def SG_CODE_gc_gx : List (BitVec 32) := [
  0x000012b7#32, 0x0602b383#32, 0x0243de13#32, 0x001e7e13#32, 0x005e1e13#32, 0x00020eb7#32, 0x060e8e93#32, 0x41ce8e33#32,
  0x000e3e03#32, 0x030e1e13#32, 0x01c3c3b3#32, 0x0672b023#32, 0x830ff06f#32
]
theorem codeAt_SG_gc_gx : CodeAt signImage 0x21fc#64 SG_CODE_gc_gx := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1151).take 13 = SG_CODE_gc_gx := by decide +kernel
  exact h ▸ List.take_prefix 13 (signImage.code.drop 1151)
def SG_CODE_gc_l3 : List (BitVec 32) := [
  0x010004b7#32, 0xcb048493#32, 0x00741293#32, 0x005484b3#32, 0x0004bd83#32, 0x0604b283#32, 0x00001337#32, 0x10030313#32,
  0x00033383#32, 0x0053de33#32, 0x00100e93#32, 0x01be9eb3#32, 0xfffe8e93#32, 0x01de7933#32, 0x01b282b3#32, 0x0053d9b3#32,
  0x00040513#32, 0x00194593#32, 0x00098613#32, 0x00000693#32, 0x00559293#32, 0x00022337#32, 0x006282b3#32, 0x0002b503#32,
  0x0082b583#32, 0x0102b603#32, 0x000022b7#32, 0xa0028293#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x0584b303#32,
  0x00100393#32, 0x006393b3#32, 0xfff38393#32, 0x00757b33#32, 0x000012b7#32, 0x0132b423#32, 0x00001337#32, 0x08030313#32,
  0x00033383#32, 0x0072b823#32, 0x00833383#32, 0x0072bc23#32, 0x01033383#32, 0x0272b023#32, 0x01833383#32, 0x0272b423#32,
  0x0202b823#32, 0x0202bc23#32, 0x00841b93#32, 0x024beb93#32, 0x00c91293#32, 0x005bebb3#32, 0x00000a13#32, 0x0684ba83#32,
  0x000012b7#32, 0x018a1313#32, 0x006be333#32, 0x0062b023#32, 0x00000293#32, 0x00001537#32, 0x04000593#32, 0x00001637#32,
  0x04060613#32, 0x00000073#32, 0x00040513#32, 0x00100593#32, 0x000b0613#32, 0x840ff0ef#32, 0x00051a63#32, 0x001a0a13#32,
  0xfd5a60e3#32, 0x00100513#32, 0xe65ff06f#32, 0x00341293#32, 0x00001337#32, 0x0c030313#32, 0x00530333#32, 0x01433023#32,
  0x00000a13#32, 0x00040513#32, 0x00090593#32, 0x00098613#32, 0x00100693#32, 0xa49ff0ef#32, 0x00000c93#32, 0x10000c13#32,
  0x019952b3#32, 0x0012c293#32, 0x018282b3#32, 0x00529293#32, 0x00020337#32, 0x006282b3#32, 0x0002be03#32, 0x0082be83#32,
  0x0102bf03#32, 0x000c9863#32, 0x0584bf83#32, 0x01fe5e33#32, 0x01fe1e33#32, 0x00700f93#32, 0x01fc9663#32, 0x010e5e13#32,
  0x010e1e13#32, 0x0784b303#32, 0x01930333#32, 0x00531313#32, 0x000023b7#32, 0x00730333#32, 0x01c33023#32, 0x01d33423#32,
  0x01e33823#32, 0x001c5c13#32, 0x001c8c93#32, 0xf9bceae3#32, 0x00000513#32, 0xdb9ff06f#32
]
theorem codeAt_SG_gc_l3 : CodeAt signImage 0x2230#64 SG_CODE_gc_l3 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1164).take 118 = SG_CODE_gc_l3 := by decide +kernel
  exact h ▸ List.take_prefix 118 (signImage.code.drop 1164)
def SG_CODE_gc_tb : List (BitVec 32) := [
  0xf8010113#32, 0x00000413#32, 0x000204b7#32, 0x00022937#32, 0x00300513#32, 0x00040593#32, 0x00000613#32, 0x00000693#32,
  0x9a5ff0ef#32, 0x00541293#32, 0x012282b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x00140413#32, 0x10000293#32,
  0xfc5468e3#32, 0x08000993#32, 0x00100a13#32, 0x00000a93#32, 0x01598b33#32, 0x006b1293#32, 0x009282b3#32, 0x0002b603#32,
  0x0082b683#32, 0x0102b703#32, 0x0202b783#32, 0x0282b803#32, 0x0302b883#32, 0x00ca1513#32, 0x32056513#32, 0x010a9313#32,
  0x00656533#32, 0x00000593#32, 0xc95fe0ef#32, 0xc51fe0ef#32, 0x005b1293#32, 0x009282b3#32, 0x00a2b023#32, 0x00b2b423#32,
  0x00c2b823#32, 0x001a8a93#32, 0xfb3ae4e3#32, 0x0019d993#32, 0x001a0a13#32, 0x00200293#32, 0xf859fae3#32, 0x08010113#32,
  0x000012b7#32, 0xb39fe06f#32
]
theorem codeAt_SG_gc_tb : CodeAt signImage 0x2408#64 SG_CODE_gc_tb := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1282).take 50 = SG_CODE_gc_tb := by decide +kernel
  exact h ▸ List.take_prefix 50 (signImage.code.drop 1282)
theorem codeAt_SG_gc_hnm : CodeAt signImage 0x24d0#64 CODE_gc_hnm := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1332).take 14 = CODE_gc_hnm := by decide +kernel
  exact h ▸ List.take_prefix 14 (signImage.code.drop 1332)
def SG_CODE_muladd_u32 : List (BitVec 32) := [
  0x000042b7#32, 0x80028293#32, 0x00004337#32, 0x98030313#32, 0x00058393#32, 0x0002be03#32, 0x02ae0eb3#32, 0x007e8eb3#32,
  0x020e9f13#32, 0x020f5f13#32, 0x020ed393#32, 0x01e2b023#32, 0x00828293#32, 0xfe62e0e3#32, 0x00008067#32
]
theorem codeAt_SG_muladd_u32 : CodeAt signImage 0x2508#64 SG_CODE_muladd_u32 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1346).take 15 = SG_CODE_muladd_u32 := by decide +kernel
  exact h ▸ List.take_prefix 15 (signImage.code.drop 1346)
def SG_CODE_bit_put : List (BitVec 32) := [
  0x00355293#32, 0x00757313#32, 0x000023b7#32, 0x80038393#32, 0x005383b3#32, 0x00659e33#32, 0x0003ce83#32, 0x01ceeeb3#32,
  0x01d38023#32, 0x008e5e13#32, 0x0013ce83#32, 0x01ceeeb3#32, 0x01d380a3#32, 0x008e5e13#32, 0x0023ce83#32, 0x01ceeeb3#32,
  0x01d38123#32, 0x008e5e13#32, 0x0033ce83#32, 0x01ceeeb3#32, 0x01d381a3#32, 0x00008067#32
]
theorem codeAt_SG_bit_put : CodeAt signImage 0x2544#64 SG_CODE_bit_put := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1361).take 22 = SG_CODE_bit_put := by decide +kernel
  exact h ▸ List.take_prefix 22 (signImage.code.drop 1361)
def SG_CODE_sym_horner : List (BitVec 32) := [
  0x09b00e13#32, 0x00561293#32, 0x00002337#32, 0x006282b3#32, 0x08763313#32, 0x03830313#32, 0x0082b383#32, 0x0063d3b3#32,
  0x00239313#32, 0x006383b3#32, 0x0102b303#32, 0x006383b3#32, 0x03c585b3#32, 0x007585b3#32, 0xfff60613#32, 0xfcd654e3#32,
  0x00008067#32
]
theorem codeAt_SG_sym_horner : CodeAt signImage 0x259c#64 SG_CODE_sym_horner := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1383).take 17 = SG_CODE_sym_horner := by decide +kernel
  exact h ▸ List.take_prefix 17 (signImage.code.drop 1383)
def SG_CODE_pack_sig2 : List (BitVec 32) := [
  0xfc010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x000022b7#32, 0x80028293#32, 0x07028313#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x05000413#32, 0x000024b7#32,
  0x00000913#32, 0x08700993#32, 0x00000a13#32, 0x00040513#32, 0x0004b583#32, 0x00800613#32, 0xeb9fe0ef#32, 0x00840513#32,
  0x0084ba83#32, 0x000a8593#32, 0x00700613#32, 0xea5fe0ef#32, 0x000a0513#32, 0x007a9593#32, 0x03f5d593#32, 0xee9ff0ef#32,
  0x00f40413#32, 0x02048493#32, 0x001a0a13#32, 0x00190913#32, 0xfb396ee3#32, 0x00000913#32, 0x02a00993#32, 0x00d00a93#32,
  0x00500293#32, 0x06590a63#32, 0x00d00a93#32, 0x00f00293#32, 0x06590463#32, 0x00c00a93#32, 0x01900293#32, 0x04590e63#32,
  0x00b00a93#32, 0x02200293#32, 0x04590863#32, 0x01000a93#32, 0x02900293#32, 0x04590263#32, 0x00040513#32, 0x0004b583#32,
  0x00800613#32, 0xe2dfe0ef#32, 0x00840513#32, 0x0084ba83#32, 0x000a8593#32, 0x00600613#32, 0xe19fe0ef#32, 0x000a0513#32,
  0x008a9593#32, 0x0385d593#32, 0xe5dff0ef#32, 0x00e40413#32, 0x008a0a13#32, 0x0700006f#32, 0x0004b303#32, 0x0084b383#32,
  0x04000e13#32, 0x415e0e33#32, 0x01535eb3#32, 0x01c39f33#32, 0x01eeeeb3#32, 0x0153dfb3#32, 0x03f13c23#32, 0x00040513#32,
  0x000e8593#32, 0x00800613#32, 0xdc9fe0ef#32, 0x00840513#32, 0x03813583#32, 0x00400613#32, 0xdb9fe0ef#32, 0x0084b303#32,
  0x00831313#32, 0x028a8393#32, 0x000a0513#32, 0x007355b3#32, 0xdf5ff0ef#32, 0x00c40413#32, 0x01800293#32, 0x415282b3#32,
  0x005a0a33#32, 0x02048493#32, 0x00190913#32, 0xf13968e3#32, 0x000022b7#32, 0x80028293#32, 0x00001337#32, 0xa7b30313#32,
  0x00000393#32, 0x03c00e13#32, 0x00728eb3#32, 0x000ecf03#32, 0x00730eb3#32, 0x01ee8023#32, 0x00138393#32, 0xffc3e6e3#32,
  0x03c2ca83#32, 0x00001337#32, 0x0a033383#32, 0x0a833e03#32, 0x0b033e83#32, 0x0c033503#32, 0x0c833583#32, 0x0d033603#32,
  0x0d833683#32, 0x0126da13#32, 0x01100293#32, 0x025a0a33#32, 0x01265293#32, 0x005a0a33#32, 0x01600293#32, 0x025a0a33#32,
  0x0125d293#32, 0x005a0a33#32, 0x01600293#32, 0x025a0a33#32, 0x01255293#32, 0x005a0a33#32, 0x02e51513#32, 0x02e55513#32,
  0x02e59593#32, 0x02e5d593#32, 0x02e61613#32, 0x02e65613#32, 0x02e69693#32, 0x02e6d693#32, 0x000e8713#32, 0x00151513#32,
  0x00a76733#32, 0x01359593#32, 0x00b76733#32, 0x02561613#32, 0x00c76733#32, 0x03769293#32, 0x00576733#32, 0x0096d793#32,
  0x009a9293#32, 0x0057e7b3#32, 0x000042b7#32, 0x80028293#32, 0x02039313#32, 0x02035313#32, 0x0062b023#32, 0x0203d313#32,
  0x0062b423#32, 0x020e1313#32, 0x02035313#32, 0x0062b823#32, 0x020e5313#32, 0x0062bc23#32, 0x02071313#32, 0x02035313#32,
  0x0262b023#32, 0x02075313#32, 0x0262b423#32, 0x02f2b823#32, 0x03828313#32, 0x18028393#32, 0x00033023#32, 0x00830313#32,
  0xfe736ce3#32, 0x000a0593#32, 0x0b000613#32, 0x0b000693#32, 0xcedff0ef#32, 0x00060913#32, 0x00fd0537#32, 0xb5c50513#32,
  0xc49ff0ef#32, 0x226769b7#32, 0x1f198993#32, 0x02099993#32, 0x0209d993#32, 0x00000593#32, 0x00090613#32, 0xffd90693#32,
  0xcbdff0ef#32, 0x00060913#32, 0x00098513#32, 0xc1dff0ef#32, 0xfe0952e3#32, 0x00001437#32, 0xab740413#32, 0x000044b7#32,
  0x80048493#32, 0x00000913#32, 0x02f00993#32, 0x00040513#32, 0x0004b583#32, 0x00400613#32, 0xbd9fe0ef#32, 0x00440413#32,
  0x00848493#32, 0x00190913#32, 0xff3962e3#32, 0x00040513#32, 0x0004b583#32, 0x00100613#32, 0xbb9fe0ef#32, 0x00013083#32,
  0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x04010113#32, 0x00008067#32
]
theorem codeAt_SG_pack_sig2 : CodeAt signImage 0x25e0#64 SG_CODE_pack_sig2 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1400).take 224 = SG_CODE_pack_sig2 := by decide +kernel
  exact h ▸ List.take_prefix 224 (signImage.code.drop 1400)

/-! ### VF labels and function slices -/
abbrev VF_PC_start : BitVec 64 := 0x1000#64
abbrev VF_PC_ver_exit : BitVec 64 := 0x107c#64
abbrev VF_PC_ver_fail : BitVec 64 := 0x1084#64
abbrev VF_PC_hout_nodem : BitVec 64 := 0x108c#64
abbrev VF_PC_hout_nodec : BitVec 64 := 0x1094#64
abbrev VF_PC_hash_merge_m : BitVec 64 := 0x10cc#64
abbrev VF_PC_hash_merge_c : BitVec 64 := 0x10e4#64
abbrev VF_PC_hash64 : BitVec 64 := 0x1108#64
abbrev VF_PC_run_chain_c : BitVec 64 := 0x1120#64
abbrev VF_PC_run_chain_c_loop : BitVec 64 := 0x113c#64
abbrev VF_PC_run_chain_c_done : BitVec 64 := 0x117c#64
abbrev VF_PC_unrank_shape : BitVec 64 := 0x1180#64
abbrev VF_PC_unrank_k_loop : BitVec 64 := 0x11b0#64
abbrev VF_PC_unrank_hi_ok : BitVec 64 := 0x11c0#64
abbrev VF_PC_unrank_d_loop : BitVec 64 := 0x11c8#64
abbrev VF_PC_unrank_pick_done : BitVec 64 := 0x11e4#64
abbrev VF_PC_check_hmsg : BitVec 64 := 0x1204#64
abbrev VF_PC_decode_hmsg : BitVec 64 := 0x123c#64
abbrev VF_PC_dec_edges_loop : BitVec 64 := 0x1270#64
abbrev VF_PC_dec_gl_loop : BitVec 64 := 0x12c4#64
abbrev VF_PC_dec_gl_no_skip : BitVec 64 := 0x12e0#64
abbrev VF_PC_dec_gl_no_reload : BitVec 64 := 0x12f8#64
abbrev VF_PC_dec_dig : BitVec 64 := 0x1320#64
abbrev VF_PC_wots_eval_digest : BitVec 64 := 0x132c#64
abbrev VF_PC_wed_loop : BitVec 64 := 0x1388#64
abbrev VF_PC_wed_same : BitVec 64 := 0x1394#64
abbrev VF_PC_wed_ok : BitVec 64 := 0x13d0#64
abbrev VF_PC_wed_fail : BitVec 64 := 0x13f0#64
abbrev VF_PC_divmod_u32_o : BitVec 64 := 0x13fc#64
abbrev VF_PC_divmod_loop_o : BitVec 64 := 0x1408#64
abbrev VF_PC_bit_get_o : BitVec 64 := 0x1430#64
abbrev VF_PC_load_le_bytes : BitVec 64 := 0x1480#64
abbrev VF_PC_load_le_loop : BitVec 64 := 0x1490#64
abbrev VF_PC_unpack_sig : BitVec 64 := 0x14b0#64
abbrev VF_PC_us_tail_load : BitVec 64 := 0x14cc#64
abbrev VF_PC_us_q13_grp : BitVec 64 := 0x14f8#64
abbrev VF_PC_us_q13_inner : BitVec 64 := 0x1510#64
abbrev VF_PC_us_q10_inner : BitVec 64 := 0x1548#64
abbrev VF_PC_us_chk_top : BitVec 64 := 0x156c#64
abbrev VF_PC_us_mid_zero : BitVec 64 := 0x1648#64
abbrev VF_PC_us_mid_copy : BitVec 64 := 0x166c#64
abbrev VF_PC_us_chain_loop : BitVec 64 := 0x1698#64
abbrev VF_PC_us_merkle_loop : BitVec 64 := 0x16ec#64
abbrev VF_PC_us_chk15 : BitVec 64 := 0x1700#64
abbrev VF_PC_us_chk25 : BitVec 64 := 0x1710#64
abbrev VF_PC_us_chk34 : BitVec 64 := 0x1720#64
abbrev VF_PC_us_m_uncarried : BitVec 64 := 0x1730#64
abbrev VF_PC_us_m_carried : BitVec 64 := 0x1774#64
abbrev VF_PC_us_m_next : BitVec 64 := 0x17ec#64
abbrev VF_PC_us_invalid : BitVec 64 := 0x1800#64
abbrev VF_PC_us_exit : BitVec 64 := 0x1804#64
abbrev VF_PC_bgs_verify : BitVec 64 := 0x1810#64
abbrev VF_PC_bv_round_loop : BitVec 64 := 0x1830#64
abbrev VF_PC_bv_chk5 : BitVec 64 := 0x1878#64
abbrev VF_PC_bv_chk11 : BitVec 64 := 0x1890#64
abbrev VF_PC_bv_is_gl : BitVec 64 := 0x18ac#64
abbrev VF_PC_bv_shape_done : BitVec 64 := 0x18bc#64
abbrev VF_PC_bv_no_guard : BitVec 64 := 0x1928#64
abbrev VF_PC_bv_do_leaf : BitVec 64 := 0x1934#64
abbrev VF_PC_bv_climb_loop : BitVec 64 := 0x1968#64
abbrev VF_PC_bv_sib_left : BitVec 64 := 0x1a48#64
abbrev VF_PC_bv_do_merge : BitVec 64 := 0x1a60#64
abbrev VF_PC_bv_top5_swap : BitVec 64 := 0x1ae0#64
abbrev VF_PC_bv_top5_hash : BitVec 64 := 0x1af8#64
abbrev VF_PC_bv_top_loop : BitVec 64 := 0x1b24#64
abbrev VF_PC_bv_top_swap : BitVec 64 := 0x1b64#64
abbrev VF_PC_bv_top_hash : BitVec 64 := 0x1b7c#64
abbrev VF_PC_bv_top_done : BitVec 64 := 0x1bc0#64
abbrev VF_PC_bv_ep : BitVec 64 := 0x1bc4#64
abbrev VF_PC_ht_verify : BitVec 64 := 0x1bd0#64
abbrev VF_PC_hv_layer_loop : BitVec 64 := 0x1bdc#64
abbrev VF_PC_hv_wbuf_zero : BitVec 64 := 0x1c98#64
abbrev VF_PC_hv_wots_loop : BitVec 64 := 0x1cd0#64
abbrev VF_PC_hv_xmss_loop : BitVec 64 := 0x1d84#64
abbrev VF_PC_hv_no_splice : BitVec 64 := 0x1da8#64
abbrev VF_PC_hv_xmss_swap : BitVec 64 := 0x1dd0#64
abbrev VF_PC_hv_xmss_hash : BitVec 64 := 0x1de8#64
abbrev VF_PC_hv_xmss_done : BitVec 64 := 0x1e2c#64
abbrev VF_PC_hv_check_pk : BitVec 64 := 0x1e40#64
abbrev VF_PC_hv_fail : BitVec 64 := 0x1e64#64
abbrev VF_PC_hv_exit : BitVec 64 := 0x1e68#64
abbrev VF_PC_copy_hout : BitVec 64 := 0x1e6c#64
abbrev VF_PC_gc_hook : BitVec 64 := 0x1e90#64
abbrev VF_PC_gc_cstub : BitVec 64 := 0x1ebc#64
abbrev VF_PC_gc_ctop : BitVec 64 := 0x1ecc#64
abbrev VF_PC_gc_hnm : BitVec 64 := 0x1edc#64
abbrev VF_PC_divmod_u32 : BitVec 64 := 0x1f14#64
abbrev VF_PC_divmod_loop : BitVec 64 := 0x1f28#64
abbrev VF_PC_bit_get : BitVec 64 := 0x1f50#64
abbrev VF_PC_unpack_sig2 : BitVec 64 := 0x1fa4#64
abbrev VF_PC_u2_tail_load : BitVec 64 := 0x1fdc#64
abbrev VF_PC_u2_grp : BitVec 64 := 0x2028#64
abbrev VF_PC_u2_inner4 : BitVec 64 := 0x203c#64
abbrev VF_PC_u2_inner1 : BitVec 64 := 0x2074#64
abbrev VF_PC_u2_chk_top : BitVec 64 := 0x20a8#64
abbrev VF_PC_u2_mid_zero : BitVec 64 := 0x2190#64
abbrev VF_PC_u2_mid_copy : BitVec 64 := 0x21b4#64
abbrev VF_PC_u2_chain_loop : BitVec 64 := 0x21e4#64
abbrev VF_PC_u2_merkle_loop : BitVec 64 := 0x2238#64
abbrev VF_PC_u2_m_uncarried : BitVec 64 := 0x2274#64
abbrev VF_PC_u2_m_carried : BitVec 64 := 0x22b8#64
abbrev VF_PC_u2_m_next : BitVec 64 := 0x2328#64
abbrev VF_PC_u2_sym_loop : BitVec 64 := 0x2340#64
abbrev VF_PC_u2_invalid : BitVec 64 := 0x2380#64
abbrev VF_PC_u2_exit : BitVec 64 := 0x2384#64
def VF_CODE_start : List (BitVec 32) := [
  0x3a8010ef#32, 0x06051c63#32, 0x8a118293#32, 0x0002b303#32, 0x0082b383#32, 0x0102be03#32, 0x008e1e13#32, 0x003e6e13#32,
  0x00001eb7#32, 0x01ceb023#32, 0x000eb423#32, 0x006eb823#32, 0x007ebc23#32, 0x03003303#32, 0x026eb023#32, 0x03803303#32,
  0x026eb423#32, 0x04003303#32, 0x026eb823#32, 0x04803303#32, 0x026ebc23#32, 0x00000293#32, 0x00001537#32, 0x04000593#32,
  0x86118613#32, 0x00000073#32, 0x629000ef#32, 0x00050c63#32, 0x1cc000ef#32, 0x79c000ef#32, 0x359000ef#32, 0x00100293#32,
  0x00000073#32, 0x00100513#32, 0xff5ff06f#32
]
theorem codeAt_VF_start : CodeAt verifyImage 0x1000#64 VF_CODE_start := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 0).take 35 = VF_CODE_start := by decide +kernel
  exact h ▸ List.take_prefix 35 (verifyImage.code.drop 0)
def VF_CODE_hout_nodem : List (BitVec 32) := [
  0x6510006f#32, 0x00000013#32
]
theorem codeAt_VF_hout_nodem : CodeAt verifyImage 0x108c#64 VF_CODE_hout_nodem := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 35).take 2 = VF_CODE_hout_nodem := by decide +kernel
  exact h ▸ List.take_prefix 2 (verifyImage.code.drop 35)
theorem codeAt_VF_hout_nodec : CodeAt verifyImage 0x1094#64 CODE_hout_nodec := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 37).take 14 = CODE_hout_nodec := by decide +kernel
  exact h ▸ List.take_prefix 14 (verifyImage.code.drop 37)
def VF_CODE_hash_merge_m : List (BitVec 32) := [
  0x03d71393#32, 0x0076e6b3#32, 0x03d89393#32, 0x00786833#32, 0x00000713#32, 0x00000893#32
]
theorem codeAt_VF_hash_merge_m : CodeAt verifyImage 0x10cc#64 VF_CODE_hash_merge_m := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 51).take 6 = VF_CODE_hash_merge_m := by decide +kernel
  exact h ▸ List.take_prefix 6 (verifyImage.code.drop 51)
theorem codeAt_VF_hash_merge_c : CodeAt verifyImage 0x10e4#64 CODE_hash_merge_c := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 57).take 15 = CODE_hash_merge_c := by decide +kernel
  exact h ▸ List.take_prefix 15 (verifyImage.code.drop 57)
def VF_CODE_run_chain_c : List (BitVec 32) := [
  0x04088e63#32, 0x00008f13#32, 0x00001fb7#32, 0x00efb423#32, 0x020fb023#32, 0x020fb423#32, 0x020fbc23#32, 0x00f81333#32,
  0x00d36333#32, 0x006fb023#32, 0x00afb823#32, 0x00bfbc23#32, 0x02cfb823#32, 0x00000293#32, 0x000f8513#32, 0x04000593#32,
  0x040f8613#32, 0x00000073#32, 0xf2dff0ef#32, 0x00180813#32, 0xfff88893#32, 0xfc0894e3#32, 0x000f0067#32, 0x00008067#32
]
theorem codeAt_VF_run_chain_c : CodeAt verifyImage 0x1120#64 VF_CODE_run_chain_c := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 72).take 24 = VF_CODE_run_chain_c := by decide +kernel
  exact h ▸ List.take_prefix 24 (verifyImage.code.drop 72)
theorem codeAt_VF_unrank_shape : CodeAt verifyImage 0x1180#64 CODE_unrank_shape := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 96).take 33 = CODE_unrank_shape := by decide +kernel
  exact h ▸ List.take_prefix 33 (verifyImage.code.drop 96)
theorem codeAt_VF_check_hmsg : CodeAt verifyImage 0x1204#64 CODE_check_hmsg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 129).take 14 = CODE_check_hmsg := by decide +kernel
  exact h ▸ List.take_prefix 14 (verifyImage.code.drop 129)
theorem codeAt_VF_decode_hmsg : CodeAt verifyImage 0x123c#64 CODE_decode_hmsg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 143).take 60 = CODE_decode_hmsg := by decide +kernel
  exact h ▸ List.take_prefix 60 (verifyImage.code.drop 143)
def VF_CODE_wots_eval_digest : List (BitVec 32) := [
  0x8411be03#32, 0x8491be83#32, 0x003e9e93#32, 0x003ede93#32, 0x8511b303#32, 0x8591b383#32, 0x00500f13#32, 0x03e37333#32,
  0x03e3f3b3#32, 0x00730333#32, 0x03e37333#32, 0x03d31313#32, 0x006eeeb3#32, 0x010002b7#32, 0x00751313#32, 0x006282b3#32,
  0xcc82b783#32, 0xcd02b803#32, 0xcd82b883#32, 0x010888b3#32, 0xd0118f13#32, 0x00000f93#32, 0x00000693#32, 0x01069663#32,
  0x000e0713#32, 0x000e8e13#32, 0x02fe7333#32, 0x02fe5e33#32, 0x006f3023#32, 0x006f8fb3#32, 0x008f0f13#32, 0x00168693#32,
  0xfd16eee3#32, 0xcf02b383#32, 0x02777e63#32, 0xcf82b683#32, 0x02de7a63#32, 0x03c383b3#32, 0x00770733#32, 0x00058463#32,
  0x02c71263#32, 0xd002b303#32, 0x01f36e63#32, 0x41f303b3#32, 0x00f3fa63#32, 0x007f3023#32, 0x00100513#32, 0x00070593#32,
  0x00008067#32, 0x00000513#32, 0x00000593#32, 0x00008067#32
]
theorem codeAt_VF_wots_eval_digest : CodeAt verifyImage 0x132c#64 VF_CODE_wots_eval_digest := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 203).take 52 = VF_CODE_wots_eval_digest := by decide +kernel
  exact h ▸ List.take_prefix 52 (verifyImage.code.drop 203)
def VF_CODE_divmod_u32_o : List (BitVec 32) := [
  0x19918293#32, 0x10118313#32, 0x00000393#32, 0x0002be03#32, 0x02039e93#32, 0x01ceeeb3#32, 0x02aedf33#32, 0x02aef3b3#32,
  0x01e2b023#32, 0xff828293#32, 0xfe62f2e3#32, 0x00038513#32, 0x00008067#32
]
theorem codeAt_VF_divmod_u32_o : CodeAt verifyImage 0x13fc#64 VF_CODE_divmod_u32_o := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 255).take 13 = VF_CODE_divmod_u32_o := by decide +kernel
  exact h ▸ List.take_prefix 13 (verifyImage.code.drop 255)
def VF_CODE_bit_get_o : List (BitVec 32) := [
  0x00355293#32, 0x00757313#32, 0x00118393#32, 0x005383b3#32, 0x0003ce03#32, 0x0013ce83#32, 0x008e9e93#32, 0x01de6e33#32,
  0x0023ce83#32, 0x010e9e93#32, 0x01de6e33#32, 0x0033ce83#32, 0x018e9e93#32, 0x01de6e33#32, 0x006e5e33#32, 0x00100e93#32,
  0x00be9eb3#32, 0xfffe8e93#32, 0x01de7533#32, 0x00008067#32
]
theorem codeAt_VF_bit_get_o : CodeAt verifyImage 0x1430#64 VF_CODE_bit_get_o := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 268).take 20 = VF_CODE_bit_get_o := by decide +kernel
  exact h ▸ List.take_prefix 20 (verifyImage.code.drop 268)
def VF_CODE_load_le_bytes : List (BitVec 32) := [
  0x00050293#32, 0x00000513#32, 0x00000313#32, 0x00000393#32, 0x00728e33#32, 0x000e4e83#32, 0x006e9eb3#32, 0x01d56533#32,
  0x00830313#32, 0x00138393#32, 0xfeb3e4e3#32, 0x00008067#32
]
theorem codeAt_VF_load_le_bytes : CodeAt verifyImage 0x1480#64 VF_CODE_load_le_bytes := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 288).take 12 = VF_CODE_load_le_bytes := by decide +kernel
  exact h ▸ List.take_prefix 12 (verifyImage.code.drop 288)
def VF_CODE_unpack_sig : List (BitVec 32) := [
  0xfc010113#32, 0x00113023#32, 0x00001437#32, 0xb2540413#32, 0x10118493#32, 0x00000913#32, 0x01400993#32, 0x00040513#32,
  0x00400593#32, 0xfadff0ef#32, 0x00a4b023#32, 0x00440413#32, 0x00848493#32, 0x00190913#32, 0xff3962e3#32, 0x00000413#32,
  0x00d00493#32, 0x00002937#32, 0x48c27537#32, 0x39550513#32, 0x215000ef#32, 0x00000293#32, 0x00d00313#32, 0x00500393#32,
  0x02757e33#32, 0x02755533#32, 0x01c93823#32, 0x02090913#32, 0x00128293#32, 0xfe62e6e3#32, 0x00140413#32, 0xfc9466e3#32,
  0x00950537#32, 0x2f950513#32, 0x1dd000ef#32, 0x00000293#32, 0x00800313#32, 0x00500393#32, 0x02757e33#32, 0x02755533#32,
  0x01c93823#32, 0x02090913#32, 0x00128293#32, 0xfe62e6e3#32, 0x02757a33#32, 0x13918293#32, 0x1650006f#32, 0x0002be03#32,
  0x01c3e3b3#32, 0x00828293#32, 0xfe62eae3#32, 0x28039263#32, 0x10118293#32, 0x0002b303#32, 0x0082b383#32, 0x02039393#32,
  0x00736333#32, 0x0102b383#32, 0x0182be03#32, 0x020e1e13#32, 0x01c3e3b3#32, 0x0202be03#32, 0x0282be83#32, 0x020e9e93#32,
  0x01de6e33#32, 0x0302be83#32, 0x7ff37a93#32, 0x00b35f13#32, 0x03539f93#32, 0x01ff6f33#32, 0x8a118293#32, 0x01e2b023#32,
  0x00b3df13#32, 0x035e1f93#32, 0x01ff6f33#32, 0x01e2b423#32, 0x00be5f13#32, 0x001f7f13#32, 0x01e2b823#32, 0x8c118293#32,
  0x00ce5f13#32, 0x02cf1f13#32, 0x02cf5f13#32, 0x014a1a13#32, 0x014f6f33#32, 0x01e2b023#32, 0x020e5f13#32, 0x02cf1f13#32,
  0x02cf5f13#32, 0x01451513#32, 0x00af6f33#32, 0x01e2b423#32, 0x034e5f13#32, 0x3ffeff93#32, 0x00cf9f93#32, 0x01ff6f33#32,
  0x01e2b823#32, 0x00aedf13#32, 0x01e2bc23#32, 0x00118293#32, 0x0c118313#32, 0x010a9a93#32, 0x0002b023#32, 0x00828293#32,
  0xfe62ece3#32, 0x000012b7#32, 0xa7b28293#32, 0x00118313#32, 0x0b533423#32, 0x00000393#32, 0x0aa00e13#32, 0x00728eb3#32,
  0x000ecf03#32, 0x00730eb3#32, 0x01ee8023#32, 0x00138393#32, 0xffc3e6e3#32, 0x05000413#32, 0x000024b7#32, 0x00000913#32,
  0x08700993#32, 0x00000a13#32, 0x00040513#32, 0x00800593#32, 0xde1ff0ef#32, 0x00a4b023#32, 0x00840513#32, 0x00700593#32,
  0xdd1ff0ef#32, 0x00050a93#32, 0x000a0513#32, 0x00600593#32, 0x091000ef#32, 0x03851513#32, 0x00aaeab3#32, 0x0154b423#32,
  0x00f40413#32, 0x02048493#32, 0x006a0a13#32, 0x00190913#32, 0xfb396ce3#32, 0x00000913#32, 0x02a00993#32, 0x00000a93#32,
  0x00500293#32, 0x00591663#32, 0x00d00a93#32, 0x0780006f#32, 0x00f00293#32, 0x00591663#32, 0x00d00a93#32, 0x0680006f#32,
  0x01900293#32, 0x00591663#32, 0x00c00a93#32, 0x0580006f#32, 0x02200293#32, 0x78591c63#32, 0x00b00a93#32, 0x0480006f#32,
  0x00040513#32, 0x00800593#32, 0xd49ff0ef#32, 0x00a4b023#32, 0x00840513#32, 0x00600593#32, 0xd39ff0ef#32, 0x00050a93#32,
  0x000a0513#32, 0x00d00593#32, 0x7f8000ef#32, 0x03051513#32, 0x00aaeab3#32, 0x0154b423#32, 0x00e40413#32, 0x00da0a13#32,
  0x07c0006f#32, 0x00040513#32, 0x00800593#32, 0xd05ff0ef#32, 0x02a13c23#32, 0x00840513#32, 0x00400593#32, 0xcf5ff0ef#32,
  0x00050f93#32, 0x01f4bc23#32, 0x000a0513#32, 0x01d00293#32, 0x415285b3#32, 0x7ac000ef#32, 0x03813303#32, 0x0184b383#32,
  0x0004bc23#32, 0x02051513#32, 0x00a3e3b3#32, 0x01531e33#32, 0x01c4b023#32, 0x04000e93#32, 0x415e8eb3#32, 0x01d35f33#32,
  0x01539fb3#32, 0x01ff6f33#32, 0x01e4b423#32, 0x00c40413#32, 0x01d00293#32, 0x415282b3#32, 0x005a0a33#32, 0x02048493#32,
  0x00190913#32, 0xef396ce3#32, 0x00000513#32, 0x0080006f#32, 0x00100513#32, 0x00013083#32, 0x04010113#32, 0x00008067#32
]
theorem codeAt_VF_unpack_sig : CodeAt verifyImage 0x14b0#64 VF_CODE_unpack_sig := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 300).take 216 = VF_CODE_unpack_sig := by decide +kernel
  exact h ▸ List.take_prefix 216 (verifyImage.code.drop 300)
def VF_CODE_bgs_verify : List (BitVec 32) := [
  0xf9010113#32, 0x00113023#32, 0x90118293#32, 0x0002ba03#32, 0x00000493#32, 0x00000913#32, 0x00000993#32, 0x00b00413#32,
  0x00341293#32, 0x97118313#32, 0x00530333#32, 0x00033a83#32, 0x00ca9a93#32, 0x00841313#32, 0x006aeab3#32, 0x91118313#32,
  0x00530333#32, 0x00033b03#32, 0x00400b93#32, 0x01000c37#32, 0xed8c0c13#32, 0x00000f93#32, 0x00041863#32, 0xff8c0c13#32,
  0x00000c93#32, 0x0480006f#32, 0x00500293#32, 0x00541a63#32, 0x008c0c13#32, 0x01500c93#32, 0x00100f93#32, 0x0300006f#32,
  0x00b00293#32, 0x00541c63#32, 0x00300b93#32, 0x010c0c13#32, 0x02e00c93#32, 0x00100f93#32, 0x0140006f#32, 0x00241c93#32,
  0x00500293#32, 0x00546463#32, 0x001c8c93#32, 0x060f8663#32, 0xfffc8293#32, 0x00529293#32, 0x00002337#32, 0x00530333#32,
  0x00033503#32, 0x00833583#32, 0x01033603#32, 0x017c02b3#32, 0x0002c383#32, 0x00641293#32, 0x003b9313#32, 0x006282b3#32,
  0xa0118313#32, 0x006282b3#32, 0x0002b883#32, 0x41138833#32, 0x004ae693#32, 0x014b1293#32, 0x0056e6b3#32, 0x000a0713#32,
  0x01800793#32, 0x80dff0ef#32, 0x00060713#32, 0x00058693#32, 0x00050613#32, 0x0100006f#32, 0x00000613#32, 0x00000693#32,
  0x00000713#32, 0x008ae513#32, 0x014b1293#32, 0x00556533#32, 0x000a0593#32, 0x00048793#32, 0x00090813#32, 0x00098893#32,
  0xf94ff0ef#32, 0xf40ff0ef#32, 0x00050493#32, 0x00058913#32, 0x00060993#32, 0x00000d13#32, 0xfffb8d93#32, 0x41ad8db3#32,
  0x01ab52b3#32, 0x01bc0333#32, 0x00034883#32, 0x00cae693#32, 0x014d9313#32, 0x0066e6b3#32, 0x01729313#32, 0x0066e6b3#32,
  0x00048513#32, 0x00090593#32, 0x00098613#32, 0x000a0713#32, 0x01c00793#32, 0x00000813#32, 0xf78ff0ef#32, 0x00050493#32,
  0x00058913#32, 0x00060993#32, 0x01bc82b3#32, 0x00529293#32, 0x00002337#32, 0x00530333#32, 0x00033503#32, 0x00833583#32,
  0x01033603#32, 0x01bc0333#32, 0x00034383#32, 0x00641293#32, 0x003d9313#32, 0x006282b3#32, 0xa0118313#32, 0x006282b3#32,
  0x0002b883#32, 0x41138833#32, 0x01ab52b3#32, 0x0012c293#32, 0x00cae693#32, 0x014d9313#32, 0x0066e6b3#32, 0x01729313#32,
  0x0066e6b3#32, 0x000a0713#32, 0x01c00793#32, 0xf04ff0ef#32, 0x01ab52b3#32, 0x0012f313#32, 0x02031063#32, 0x00050793#32,
  0x00058813#32, 0x00060893#32, 0x00048613#32, 0x00090693#32, 0x00098713#32, 0x01c0006f#32, 0x00060713#32, 0x00058693#32,
  0x00050613#32, 0x00048793#32, 0x00090813#32, 0x00098893#32, 0x0012d293#32, 0x010ae513#32, 0x014d9313#32, 0x00656533#32,
  0x01729313#32, 0x00656533#32, 0x000a0593#32, 0xe68ff0ef#32, 0xe14ff0ef#32, 0x00050493#32, 0x00058913#32, 0x00060993#32,
  0x001d0d13#32, 0xed7d6ae3#32, 0xfff40413#32, 0xd8045ae3#32, 0x90918293#32, 0x0002ba83#32, 0x00003337#32, 0x0c030313#32,
  0x00033383#32, 0x00833e03#32, 0x01033e83#32, 0x001aff13#32, 0x020f1063#32, 0x00048613#32, 0x00090693#32, 0x00098713#32,
  0x00038793#32, 0x000e0813#32, 0x000e8893#32, 0x01c0006f#32, 0x00038613#32, 0x000e0693#32, 0x000e8713#32, 0x00048793#32,
  0x00090813#32, 0x00098893#32, 0x001ada93#32, 0x00ca9513#32, 0x51456513#32, 0x000a0593#32, 0xddcff0ef#32, 0xd80ff0ef#32,
  0x00050493#32, 0x00058913#32, 0x00060993#32, 0x00000413#32, 0x00500b13#32, 0x08740293#32, 0x00529293#32, 0x00002337#32,
  0x00530333#32, 0x00033383#32, 0x00833e03#32, 0x01033e83#32, 0x001aff13#32, 0x020f1063#32, 0x00048613#32, 0x00090693#32,
  0x00098713#32, 0x00038793#32, 0x000e0813#32, 0x000e8893#32, 0x01c0006f#32, 0x00038613#32, 0x000e0693#32, 0x000e8713#32,
  0x00048793#32, 0x00090813#32, 0x00098893#32, 0x001ada93#32, 0x00400293#32, 0x408282b3#32, 0x00829513#32, 0x01456513#32,
  0x00ca9313#32, 0x00656533#32, 0x000a0593#32, 0xd30ff0ef#32, 0x00400293#32, 0x00540e63#32, 0xce4ff0ef#32, 0x00050493#32,
  0x00058913#32, 0x00060993#32, 0x00140413#32, 0xf76464e3#32, 0x2ac000ef#32, 0x00013083#32, 0x07010113#32, 0x00008067#32
]
theorem codeAt_VF_bgs_verify : CodeAt verifyImage 0x1810#64 VF_CODE_bgs_verify := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 516).take 240 = VF_CODE_bgs_verify := by decide +kernel
  exact h ▸ List.take_prefix 240 (verifyImage.code.drop 516)
def VF_CODE_ht_verify : List (BitVec 32) := [
  0xf9010113#32, 0x00113023#32, 0x00000413#32, 0x010004b7#32, 0xcb048493#32, 0x00741293#32, 0x005484b3#32, 0x0604b283#32,
  0x0004b303#32, 0x90118393#32, 0x0003be03#32, 0x005e5eb3#32, 0x00100f13#32, 0x006f1f33#32, 0xffff0f13#32, 0x01eef933#32,
  0x006282b3#32, 0x005e59b3#32, 0x8c118293#32, 0x00341313#32, 0x006282b3#32, 0x0002b383#32, 0x00841d93#32, 0x00c91e93#32,
  0x01ddedb3#32, 0x024dee13#32, 0x01839e93#32, 0x01de6e33#32, 0x81c1b0a3#32, 0x8131b4a3#32, 0x88118313#32, 0x00033383#32,
  0x8071b8a3#32, 0x00833383#32, 0x8071bca3#32, 0x01033383#32, 0x8271b0a3#32, 0x01833383#32, 0x8271b4a3#32, 0x8201b8a3#32,
  0x8201bca3#32, 0xc94ff0ef#32, 0x00040513#32, 0x00000593#32, 0x00000613#32, 0xea8ff0ef#32, 0x1c050e63#32, 0x00058a13#32,
  0xe0118293#32, 0xf8118313#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x01cde293#32, 0x01899313#32, 0x0062e2b3#32,
  0xe0118313#32, 0x00533023#32, 0x0104bb03#32, 0x0184bb83#32, 0x0704bc83#32, 0x0784bd03#32, 0x00000c13#32, 0x00000a93#32,
  0x015c82b3#32, 0x00529293#32, 0x00002337#32, 0x00530333#32, 0x00033503#32, 0x00833583#32, 0x01033603#32, 0x003a9293#32,
  0xd0118313#32, 0x00530333#32, 0x00033803#32, 0xfffb8393#32, 0x410388b3#32, 0x018de693#32, 0x018a9293#32, 0x0056e6b3#32,
  0x00098713#32, 0x02000793#32, 0xc08ff0ef#32, 0x004a9293#32, 0xe0918313#32, 0x00530333#32, 0x00a33023#32, 0x00367393#32,
  0x03e39393#32, 0x0075e3b3#32, 0x00733423#32, 0x00265393#32, 0x015393b3#32, 0x007c6c33#32, 0x001a8a93#32, 0xf96ae2e3#32,
  0xe0118293#32, 0x1782bc23#32, 0x00000293#32, 0xe0118513#32, 0x18000593#32, 0x84118613#32, 0x00000073#32, 0xb20ff0ef#32,
  0x00050b93#32, 0x00058c13#32, 0x00060c93#32, 0x0004bb03#32, 0x00000a93#32, 0x015d02b3#32, 0x00529293#32, 0x00002337#32,
  0x00530333#32, 0x00033383#32, 0x00833e03#32, 0x01033e83#32, 0x000a9463#32, 0x0143e3b3#32, 0x01595f33#32, 0x001f7f93#32,
  0x020f9063#32, 0x000b8613#32, 0x000c0693#32, 0x000c8713#32, 0x00038793#32, 0x000e0813#32, 0x000e8893#32, 0x01c0006f#32,
  0x00038613#32, 0x000e0693#32, 0x000e8713#32, 0x000b8793#32, 0x000c0813#32, 0x000c8893#32, 0x001a8293#32, 0x001f5313#32,
  0x00841513#32, 0x02056513#32, 0x00c29393#32, 0x00756533#32, 0x01031393#32, 0x00756533#32, 0x00098593#32, 0xac0ff0ef#32,
  0x001a8a93#32, 0x016a8c63#32, 0xa74ff0ef#32, 0x00050b93#32, 0x00058c13#32, 0x00060c93#32, 0xf5dff06f#32, 0x00300293#32,
  0x00540863#32, 0x038000ef#32, 0x00140413#32, 0xda1ff06f#32, 0xa4cff0ef#32, 0x03d61293#32, 0x0055e5b3#32, 0x02003303#32,
  0x02803383#32, 0x00651863#32, 0x00759663#32, 0x00000513#32, 0x0080006f#32, 0x00100513#32, 0xd5dff06f#32
]
theorem codeAt_VF_ht_verify : CodeAt verifyImage 0x1bd0#64 VF_CODE_ht_verify := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 756).take 167 = VF_CODE_ht_verify := by decide +kernel
  exact h ▸ List.take_prefix 167 (verifyImage.code.drop 756)
theorem codeAt_VF_copy_hout : CodeAt verifyImage 0x1e6c#64 CODE_copy_hout := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 923).take 9 = CODE_copy_hout := by decide +kernel
  exact h ▸ List.take_prefix 9 (verifyImage.code.drop 923)
def VF_CODE_gc_hook : List (BitVec 32) := [
  0x000012b7#32, 0x0602b303#32, 0x03035393#32, 0x01031313#32, 0x01035313#32, 0x0662b023#32, 0x00003e37#32, 0x600e3303#32,
  0x00736333#32, 0x606e3023#32, 0xb4cff06f#32
]
theorem codeAt_VF_gc_hook : CodeAt verifyImage 0x1e90#64 VF_CODE_gc_hook := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 932).take 11 = VF_CODE_gc_hook := by decide +kernel
  exact h ▸ List.take_prefix 11 (verifyImage.code.drop 932)
def VF_CODE_gc_cstub : List (BitVec 32) := [
  0x02900293#32, 0x865918e3#32, 0x01000a93#32, 0x8adff06f#32
]
theorem codeAt_VF_gc_cstub : CodeAt verifyImage 0x1ebc#64 VF_CODE_gc_cstub := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 943).take 4 = VF_CODE_gc_cstub := by decide +kernel
  exact h ▸ List.take_prefix 4 (verifyImage.code.drop 943)
def VF_CODE_gc_ctop : List (BitVec 32) := [
  0x02755533#32, 0x1a118313#32, 0x00000393#32, 0xe94ff06f#32
]
theorem codeAt_VF_gc_ctop : CodeAt verifyImage 0x1ecc#64 VF_CODE_gc_ctop := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 947).take 4 = VF_CODE_gc_ctop := by decide +kernel
  exact h ▸ List.take_prefix 4 (verifyImage.code.drop 947)
theorem codeAt_VF_gc_hnm : CodeAt verifyImage 0x1edc#64 CODE_gc_hnm := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 951).take 14 = CODE_gc_hnm := by decide +kernel
  exact h ▸ List.take_prefix 14 (verifyImage.code.drop 951)
def VF_CODE_divmod_u32 : List (BitVec 32) := [
  0x000042b7#32, 0x97828293#32, 0x00004337#32, 0x80030313#32, 0x00000393#32, 0x0002be03#32, 0x02039e93#32, 0x01ceeeb3#32,
  0x02aedf33#32, 0x02aef3b3#32, 0x01e2b023#32, 0xff828293#32, 0xfe62f2e3#32, 0x00038513#32, 0x00008067#32
]
theorem codeAt_VF_divmod_u32 : CodeAt verifyImage 0x1f14#64 VF_CODE_divmod_u32 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 965).take 15 = VF_CODE_divmod_u32 := by decide +kernel
  exact h ▸ List.take_prefix 15 (verifyImage.code.drop 965)
def VF_CODE_bit_get : List (BitVec 32) := [
  0x00355293#32, 0x00757313#32, 0x000023b7#32, 0x80038393#32, 0x005383b3#32, 0x0003ce03#32, 0x0013ce83#32, 0x008e9e93#32,
  0x01de6e33#32, 0x0023ce83#32, 0x010e9e93#32, 0x01de6e33#32, 0x0033ce83#32, 0x018e9e93#32, 0x01de6e33#32, 0x006e5e33#32,
  0x00100e93#32, 0x00be9eb3#32, 0xfffe8e93#32, 0x01de7533#32, 0x00008067#32
]
theorem codeAt_VF_bit_get : CodeAt verifyImage 0x1f50#64 VF_CODE_bit_get := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 980).take 21 = VF_CODE_bit_get := by decide +kernel
  exact h ▸ List.take_prefix 21 (verifyImage.code.drop 980)
def VF_CODE_unpack_sig2 : List (BitVec 32) := [
  0xfc010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x00001437#32, 0xab740413#32, 0x000044b7#32, 0x80048493#32, 0x00000913#32, 0x02f00993#32, 0x00040513#32, 0x00400593#32,
  0xc9cff0ef#32, 0x00a4b023#32, 0x00440413#32, 0x00848493#32, 0x00190913#32, 0xff3962e3#32, 0x00040513#32, 0x00100593#32,
  0xc7cff0ef#32, 0x00a4b023#32, 0x226769b7#32, 0x1f198993#32, 0x02099993#32, 0x0209d993#32, 0x00000413#32, 0x02c00493#32,
  0x00002937#32, 0x00098513#32, 0xee9ff0ef#32, 0x00000293#32, 0x00400313#32, 0x09b00393#32, 0x02757e33#32, 0x02755533#32,
  0x01c93823#32, 0x02090913#32, 0x00128293#32, 0xfe62e6e3#32, 0x00140413#32, 0xfc9468e3#32, 0x00fd0537#32, 0xb5c50513#32,
  0xeb1ff0ef#32, 0x00000293#32, 0x00100313#32, 0x09b00393#32, 0x02757e33#32, 0x02755533#32, 0x01c93823#32, 0x02090913#32,
  0x00128293#32, 0xfe62e6e3#32, 0x00050a13#32, 0x000042b7#32, 0x80028293#32, 0x0302b383#32, 0x00f3d393#32, 0x03828313#32,
  0x18028e13#32, 0x00033e83#32, 0x01d3e3b3#32, 0x00830313#32, 0xffc36ae3#32, 0x2c039463#32, 0x0002b303#32, 0x0082b383#32,
  0x02039393#32, 0x00736333#32, 0x0102b383#32, 0x0182be03#32, 0x020e1e13#32, 0x01c3e3b3#32, 0x0202be03#32, 0x0282be83#32,
  0x020e9e93#32, 0x01de6e33#32, 0x0302be83#32, 0x000012b7#32, 0x0a62b023#32, 0x0a72b423#32, 0x001e7f13#32, 0x0be2b823#32,
  0x01600f93#32, 0x03fa7f33#32, 0x03fa5a33#32, 0x012f1f13#32, 0x02de1593#32, 0x02e5d593#32, 0x00bf6f33#32, 0x0de2b023#32,
  0x01600f93#32, 0x03fa7f33#32, 0x03fa5a33#32, 0x012f1f13#32, 0x01be1593#32, 0x02e5d593#32, 0x00bf6f33#32, 0x0de2b423#32,
  0x01100f93#32, 0x03fa7f33#32, 0x03fa5a33#32, 0x012f1f13#32, 0x009e1593#32, 0x02e5d593#32, 0x00bf6f33#32, 0x0de2b823#32,
  0x012a1f13#32, 0x037e5593#32, 0x00bf6f33#32, 0x009eda93#32, 0x1ffefe93#32, 0x009e9e93#32, 0x01df6f33#32, 0x0de2bc23#32,
  0x000022b7#32, 0x80028293#32, 0x07028313#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x000012b7#32, 0xa7b28293#32,
  0x00002337#32, 0x80030313#32, 0x00000393#32, 0x03c00e13#32, 0x00728eb3#32, 0x000ecf03#32, 0x00730eb3#32, 0x01ee8023#32,
  0x00138393#32, 0xffc3e6e3#32, 0x03530e23#32, 0x05000413#32, 0x000024b7#32, 0x00000913#32, 0x08700993#32, 0x00000a13#32,
  0x00040513#32, 0x00800593#32, 0xa94ff0ef#32, 0x00a4b023#32, 0x00840513#32, 0x00700593#32, 0xa84ff0ef#32, 0x00050a93#32,
  0x000a0513#32, 0x00100593#32, 0xd45ff0ef#32, 0x03851513#32, 0x00aaeab3#32, 0x0154b423#32, 0x00f40413#32, 0x02048493#32,
  0x001a0a13#32, 0x00190913#32, 0xfb396ce3#32, 0x00000913#32, 0x02a00993#32, 0x00d00a93#32, 0x00500293#32, 0x06590c63#32,
  0x00d00a93#32, 0x00f00293#32, 0x06590663#32, 0x00c00a93#32, 0x01900293#32, 0x06590063#32, 0x00b00a93#32, 0x02200293#32,
  0x04590a63#32, 0x01000a93#32, 0x02900293#32, 0x04590463#32, 0x00040513#32, 0x00800593#32, 0xa04ff0ef#32, 0x00a4b023#32,
  0x00840513#32, 0x00600593#32, 0x9f4ff0ef#32, 0x00050a93#32, 0x000a0513#32, 0x00800593#32, 0xcb5ff0ef#32, 0x03051513#32,
  0x00aaeab3#32, 0x0154b423#32, 0x00e40413#32, 0x008a0a13#32, 0x0740006f#32, 0x00040513#32, 0x00800593#32, 0x9c0ff0ef#32,
  0x02a13c23#32, 0x00840513#32, 0x00400593#32, 0x9b0ff0ef#32, 0x00a4b423#32, 0x000a0513#32, 0x01800293#32, 0x415285b3#32,
  0xc6dff0ef#32, 0x03813303#32, 0x0084b383#32, 0x02051513#32, 0x00a3e3b3#32, 0x01531e33#32, 0x01c4b023#32, 0x04000e93#32,
  0x415e8eb3#32, 0x01d35f33#32, 0x01539fb3#32, 0x01ff6f33#32, 0x01e4b423#32, 0x00c40413#32, 0x01800293#32, 0x415282b3#32,
  0x005a0a33#32, 0x02048493#32, 0x00190913#32, 0xf13964e3#32, 0x000024b7#32, 0x00000913#32, 0x0b100993#32, 0x0104b283#32,
  0x00500313#32, 0x0262d3b3#32, 0x0262f2b3#32, 0x0054b823#32, 0x08793e13#32, 0x038e0e13#32, 0x01c393b3#32, 0x0084be83#32,
  0x007eeeb3#32, 0x01d4b423#32, 0x02048493#32, 0x00190913#32, 0xfd3966e3#32, 0x00000513#32, 0x0080006f#32, 0x00100513#32,
  0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x04010113#32,
  0x00008067#32
]
theorem codeAt_VF_unpack_sig2 : CodeAt verifyImage 0x1fa4#64 VF_CODE_unpack_sig2 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1001).take 257 = VF_CODE_unpack_sig2 := by decide +kernel
  exact h ▸ List.take_prefix 257 (verifyImage.code.drop 1001)

end ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
