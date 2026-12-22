-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.Machine.Img
import ShrincsGolfCandidate.M167_2832.Machine.Rv

namespace ShrincsGolfCandidate.S2795.Machine.Img

open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Budgets

abbrev RODATA_LO : Nat := 0xfffb20
abbrev RO_RND : Nat := 0xfffdc0

abbrev ADDR_HBUF : BitVec 64 := 0x1000#64

abbrev ADDR_HOUT : BitVec 64 := 0x1040#64

abbrev ADDR_R97 : BitVec 64 := 0x1060#64

abbrev ADDR_CTRS : BitVec 64 := 0x1070#64

abbrev ADDR_CARRY : BitVec 64 := 0x1090#64

abbrev ADDR_POS : BitVec 64 := 0x10e0#64

abbrev ADDR_UINIT : BitVec 64 := 0x1110#64

abbrev ADDR_BGS_DIGS : BitVec 64 := 0x1240#64

abbrev ADDR_WOTS_DIGS : BitVec 64 := 0x1260#64

abbrev ADDR_AUTH0 : BitVec 64 := 0x1360#64

abbrev ADDR_SINGLE : BitVec 64 := 0x13c0#64

abbrev ADDR_LEAVES : BitVec 64 := 0x1400#64

abbrev ADDR_OWNERS : BitVec 64 := 0x1480#64

abbrev ADDR_BGS_RK : BitVec 64 := 0x1500#64

abbrev ADDR_WBUF : BitVec 64 := 0x1600#64

abbrev ADDR_SMALL_DIGS : BitVec 64 := 0x1a00#64

abbrev ADDR_COEF_A : BitVec 64 := 0x4100#64

abbrev ADDR_COEF_B : BitVec 64 := 0x4300#64

abbrev ADDR_L3_HEAP : BitVec 64 := 0x50000#64

abbrev ADDR_HT_HEAP : BitVec 64 := 0x100000#64

-- from the right, so the kernel only needs the length of that routine.
private def Placed (im : Image) (xs : List (BitVec 32)) (n : Nat) : Prop :=
  xs <+: im.code ∧ xs.length = n

private theorem peel {im : Image} {xs ys : List (BitVec 32)} {n : Nat}
    (h : Placed im (xs ++ ys) n) (pc : BitVec 64) (i k : Nat)
    (hlen : ys.length = k) (ht : i + k = n)
    (hp : pc.toNat = 0x1000 + 4 * i) (hb : 0x1000 + 4 * n < 2 ^ 64) :
    Placed im xs i ∧ CodeAt im pc ys := by
  obtain ⟨hpref, he⟩ := h
  rw [List.length_append, hlen] at he
  have hi := Nat.add_right_cancel (he.trans ht.symm)
  refine ⟨⟨(List.prefix_append _ _).trans hpref, hi⟩, ?_⟩
  obtain ⟨tail, ht'⟩ := hpref
  exact CodeAt.of_append ht'.symm pc (by rw [hi, hp]) (by rw [hi, hlen, ht]; exact hb)

private theorem startBlock {im : Image} {xs : List (BitVec 32)} {n : Nat}
    (h : Placed im xs n) (hb : 0x1000 + 4 * n < 2 ^ 64) : CodeAt im 0x1000#64 xs :=
  ⟨by decide, by decide, by rw [h.2]; exact hb, h.1⟩

abbrev SG_PC_sg_start : BitVec 64 := 0x1000#64
abbrev SG_PC_hout_node_c1 : BitVec 64 := 0x12f0#64
abbrev SG_PC_hout_nodem : BitVec 64 := 0x1320#64
abbrev SG_PC_hash_merge_m : BitVec 64 := 0x1354#64
abbrev SG_PC_run_chain : BitVec 64 := 0x13a4#64
abbrev SG_PC_rep_nodem : BitVec 64 := 0x1458#64
abbrev SG_PC_mulmod : BitVec 64 := 0x14ac#64
abbrev SG_PC_coefs : BitVec 64 := 0x1574#64
abbrev SG_PC_poly_at : BitVec 64 := 0x16b4#64
abbrev SG_PC_leaf_pos : BitVec 64 := 0x1708#64
abbrev SG_PC_ht_leaf : BitVec 64 := 0x1724#64
abbrev SG_PC_ht_tree : BitVec 64 := 0x18d8#64
abbrev SG_PC_divmod_144_nhtx : BitVec 64 := 0x1ad0#64
abbrev SG_PC_divmod_128_64 : BitVec 64 := 0x1b34#64
abbrev SG_PC_unrank_cw : BitVec 64 := 0x1b7c#64
abbrev SG_PC_check_hmsg : BitVec 64 := 0x1bfc#64
abbrev SG_PC_decode_hmsg_fields : BitVec 64 := 0x1cc4#64
abbrev SG_PC_build_dp0_only : BitVec 64 := 0x1ea4#64
abbrev SG_PC_unrank_wots : BitVec 64 := 0x1f60#64
abbrev SG_PC_unrank_half : BitVec 64 := 0x2034#64
abbrev SG_PC_store_le_bytes : BitVec 64 := 0x2070#64
abbrev SG_PC_muladd_limbs32 : BitVec 64 := 0x2088#64
abbrev SG_PC_bgs_build_owner : BitVec 64 := 0x20c4#64
abbrev SG_PC_bgs_sign : BitVec 64 := 0x2508#64
abbrev SG_PC_restore : BitVec 64 := 0x26d0#64
abbrev SG_PC_ht_open3 : BitVec 64 := 0x270c#64
abbrev SG_PC_ht_sign : BitVec 64 := 0x27c0#64
abbrev SG_PC_hs_coefs : BitVec 64 := 0x2b34#64
abbrev SG_PC_pack_sig : BitVec 64 := 0x2b50#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem signLayout :
    CodeAt signImage SG_PC_sg_start CODE_sg_start ∧
    CodeAt signImage SG_PC_hout_node_c1 CODE_hout_node_c1 ∧
    CodeAt signImage SG_PC_hout_nodem CODE_hout_nodem ∧
    CodeAt signImage SG_PC_hash_merge_m CODE_hash_merge_m ∧
    CodeAt signImage SG_PC_run_chain CODE_run_chain ∧
    CodeAt signImage SG_PC_rep_nodem CODE_rep_nodem ∧
    CodeAt signImage SG_PC_mulmod CODE_mulmod ∧
    CodeAt signImage SG_PC_coefs CODE_coefs ∧
    CodeAt signImage SG_PC_poly_at CODE_poly_at ∧
    CodeAt signImage SG_PC_leaf_pos CODE_leaf_pos ∧
    CodeAt signImage SG_PC_ht_leaf CODE_SG_ht_leaf ∧
    CodeAt signImage SG_PC_ht_tree CODE_SG_ht_tree ∧
    CodeAt signImage SG_PC_divmod_144_nhtx CODE_divmod_144_nhtx ∧
    CodeAt signImage SG_PC_divmod_128_64 CODE_divmod_128_64 ∧
    CodeAt signImage SG_PC_unrank_cw CODE_unrank_cw ∧
    CodeAt signImage SG_PC_check_hmsg CODE_check_hmsg ∧
    CodeAt signImage SG_PC_decode_hmsg_fields CODE_decode_hmsg_fields ∧
    CodeAt signImage SG_PC_build_dp0_only CODE_build_dp0_only ∧
    CodeAt signImage SG_PC_unrank_wots CODE_unrank_wots ∧
    CodeAt signImage SG_PC_unrank_half CODE_unrank_half ∧
    CodeAt signImage SG_PC_store_le_bytes CODE_store_le_bytes ∧
    CodeAt signImage SG_PC_muladd_limbs32 CODE_muladd_limbs32 ∧
    CodeAt signImage SG_PC_bgs_build_owner CODE_bgs_build_owner ∧
    CodeAt signImage SG_PC_bgs_sign CODE_bgs_sign ∧
    CodeAt signImage SG_PC_restore CODE_restore ∧
    CodeAt signImage SG_PC_ht_open3 CODE_ht_open3 ∧
    CodeAt signImage SG_PC_ht_sign CODE_ht_sign ∧
    CodeAt signImage SG_PC_hs_coefs CODE_hs_coefs ∧
    CodeAt signImage SG_PC_pack_sig CODE_pack_sig := by
  have whole : Placed signImage (CODE_sg_start ++ CODE_hout_node_c1 ++ CODE_hout_nodem ++ CODE_hash_merge_m ++ CODE_run_chain ++ CODE_rep_nodem ++ CODE_mulmod ++ CODE_coefs ++ CODE_poly_at ++ CODE_leaf_pos ++ CODE_SG_ht_leaf ++ CODE_SG_ht_tree ++ CODE_divmod_144_nhtx ++ CODE_divmod_128_64 ++ CODE_unrank_cw ++ CODE_check_hmsg ++ CODE_decode_hmsg_fields ++ CODE_build_dp0_only ++ CODE_unrank_wots ++ CODE_unrank_half ++ CODE_store_le_bytes ++ CODE_muladd_limbs32 ++ CODE_bgs_build_owner ++ CODE_bgs_sign ++ CODE_restore ++ CODE_ht_open3 ++ CODE_ht_sign ++ CODE_hs_coefs ++ CODE_pack_sig) 1945 :=
    ⟨List.prefix_refl _, by simp only [List.length_append]; rfl⟩
  have p28 := peel whole SG_PC_pack_sig 1748 197 rfl rfl rfl (by decide)
  have p27 := peel p28.1 SG_PC_hs_coefs 1741 7 rfl rfl rfl (by decide)
  have p26 := peel p27.1 SG_PC_ht_sign 1520 221 rfl rfl rfl (by decide)
  have p25 := peel p26.1 SG_PC_ht_open3 1475 45 rfl rfl rfl (by decide)
  have p24 := peel p25.1 SG_PC_restore 1460 15 rfl rfl rfl (by decide)
  have p23 := peel p24.1 SG_PC_bgs_sign 1346 114 rfl rfl rfl (by decide)
  have p22 := peel p23.1 SG_PC_bgs_build_owner 1073 273 rfl rfl rfl (by decide)
  have p21 := peel p22.1 SG_PC_muladd_limbs32 1058 15 rfl rfl rfl (by decide)
  have p20 := peel p21.1 SG_PC_store_le_bytes 1052 6 rfl rfl rfl (by decide)
  have p19 := peel p20.1 SG_PC_unrank_half 1037 15 rfl rfl rfl (by decide)
  have p18 := peel p19.1 SG_PC_unrank_wots 984 53 rfl rfl rfl (by decide)
  have p17 := peel p18.1 SG_PC_build_dp0_only 937 47 rfl rfl rfl (by decide)
  have p16 := peel p17.1 SG_PC_decode_hmsg_fields 817 120 rfl rfl rfl (by decide)
  have p15 := peel p16.1 SG_PC_check_hmsg 767 50 rfl rfl rfl (by decide)
  have p14 := peel p15.1 SG_PC_unrank_cw 735 32 rfl rfl rfl (by decide)
  have p13 := peel p14.1 SG_PC_divmod_128_64 717 18 rfl rfl rfl (by decide)
  have p12 := peel p13.1 SG_PC_divmod_144_nhtx 692 25 rfl rfl rfl (by decide)
  have p11 := peel p12.1 SG_PC_ht_tree 566 126 rfl rfl rfl (by decide)
  have p10 := peel p11.1 SG_PC_ht_leaf 457 109 rfl rfl rfl (by decide)
  have p9 := peel p10.1 SG_PC_leaf_pos 450 7 rfl rfl rfl (by decide)
  have p8 := peel p9.1 SG_PC_poly_at 429 21 rfl rfl rfl (by decide)
  have p7 := peel p8.1 SG_PC_coefs 349 80 rfl rfl rfl (by decide)
  have p6 := peel p7.1 SG_PC_mulmod 299 50 rfl rfl rfl (by decide)
  have p5 := peel p6.1 SG_PC_rep_nodem 278 21 rfl rfl rfl (by decide)
  have p4 := peel p5.1 SG_PC_run_chain 233 45 rfl rfl rfl (by decide)
  have p3 := peel p4.1 SG_PC_hash_merge_m 213 20 rfl rfl rfl (by decide)
  have p2 := peel p3.1 SG_PC_hout_nodem 200 13 rfl rfl rfl (by decide)
  have p1 := peel p2.1 SG_PC_hout_node_c1 188 12 rfl rfl rfl (by decide)
  exact ⟨startBlock p1.1 (by decide), p1.2, p2.2, p3.2, p4.2, p5.2, p6.2, p7.2, p8.2, p9.2, p10.2, p11.2, p12.2, p13.2, p14.2, p15.2, p16.2, p17.2, p18.2, p19.2, p20.2, p21.2, p22.2, p23.2, p24.2, p25.2, p26.2, p27.2, p28.2⟩

theorem codeAt_SG_hout_node_c1 : CodeAt signImage SG_PC_hout_node_c1 CODE_hout_node_c1 :=
  signLayout.2.1
theorem codeAt_SG_hout_nodem : CodeAt signImage SG_PC_hout_nodem CODE_hout_nodem :=
  signLayout.2.2.1
theorem codeAt_SG_hash_merge_m : CodeAt signImage SG_PC_hash_merge_m CODE_hash_merge_m :=
  signLayout.2.2.2.1
theorem codeAt_SG_run_chain : CodeAt signImage SG_PC_run_chain CODE_run_chain :=
  signLayout.2.2.2.2.1
theorem codeAt_SG_rep_nodem : CodeAt signImage SG_PC_rep_nodem CODE_rep_nodem :=
  signLayout.2.2.2.2.2.1
theorem codeAt_SG_mulmod : CodeAt signImage SG_PC_mulmod CODE_mulmod :=
  signLayout.2.2.2.2.2.2.1
theorem codeAt_SG_coefs : CodeAt signImage SG_PC_coefs CODE_coefs :=
  signLayout.2.2.2.2.2.2.2.1
theorem codeAt_SG_poly_at : CodeAt signImage SG_PC_poly_at CODE_poly_at :=
  signLayout.2.2.2.2.2.2.2.2.1
theorem codeAt_SG_leaf_pos : CodeAt signImage SG_PC_leaf_pos CODE_leaf_pos :=
  signLayout.2.2.2.2.2.2.2.2.2.1
theorem codeAt_SG_ht_leaf : CodeAt signImage SG_PC_ht_leaf CODE_SG_ht_leaf :=
  signLayout.2.2.2.2.2.2.2.2.2.2.1
theorem codeAt_SG_ht_tree : CodeAt signImage SG_PC_ht_tree CODE_SG_ht_tree :=
  signLayout.2.2.2.2.2.2.2.2.2.2.2.1
theorem codeAt_SG_ht_open3 : CodeAt signImage SG_PC_ht_open3 CODE_ht_open3 :=
  signLayout.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem codeAt_SG_ht_sign : CodeAt signImage SG_PC_ht_sign CODE_ht_sign :=
  signLayout.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

abbrev VF_PC_vf_start : BitVec 64 := 0x1000#64
abbrev VF_PC_hout_node_c1 : BitVec 64 := 0x1168#64
abbrev VF_PC_hout_nodem : BitVec 64 := 0x1198#64
abbrev VF_PC_hash_merge_m : BitVec 64 := 0x11cc#64
abbrev VF_PC_run_chain : BitVec 64 := 0x121c#64
abbrev VF_PC_rep_nodem : BitVec 64 := 0x12d0#64
abbrev VF_PC_leaf_pos : BitVec 64 := 0x1324#64
abbrev VF_PC_divmod_144_nhtx : BitVec 64 := 0x1340#64
abbrev VF_PC_divmod_128_64 : BitVec 64 := 0x13a4#64
abbrev VF_PC_unrank_cw : BitVec 64 := 0x13ec#64
abbrev VF_PC_check_hmsg : BitVec 64 := 0x146c#64
abbrev VF_PC_decode_hmsg_fields : BitVec 64 := 0x1534#64
abbrev VF_PC_build_dp0_only : BitVec 64 := 0x1714#64
abbrev VF_PC_unrank_wots : BitVec 64 := 0x17d0#64
abbrev VF_PC_unrank_half : BitVec 64 := 0x18a4#64
abbrev VF_PC_load_le_bytes : BitVec 64 := 0x18e0#64
abbrev VF_PC_load_le_15 : BitVec 64 := 0x190c#64
abbrev VF_PC_divmod_limbs32 : BitVec 64 := 0x19b8#64
abbrev VF_PC_unpack_sig : BitVec 64 := 0x19f8#64
abbrev VF_PC_bgs_verify : BitVec 64 := 0x1cbc#64
abbrev VF_PC_ht_verify : BitVec 64 := 0x2048#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem verifyLayout :
    CodeAt verifyImage VF_PC_vf_start CODE_vf_start ∧
    CodeAt verifyImage VF_PC_hout_node_c1 CODE_hout_node_c1 ∧
    CodeAt verifyImage VF_PC_hout_nodem CODE_hout_nodem ∧
    CodeAt verifyImage VF_PC_hash_merge_m CODE_hash_merge_m ∧
    CodeAt verifyImage VF_PC_run_chain CODE_run_chain ∧
    CodeAt verifyImage VF_PC_rep_nodem CODE_rep_nodem ∧
    CodeAt verifyImage VF_PC_leaf_pos CODE_leaf_pos ∧
    CodeAt verifyImage VF_PC_divmod_144_nhtx CODE_divmod_144_nhtx ∧
    CodeAt verifyImage VF_PC_divmod_128_64 CODE_divmod_128_64 ∧
    CodeAt verifyImage VF_PC_unrank_cw CODE_unrank_cw ∧
    CodeAt verifyImage VF_PC_check_hmsg CODE_check_hmsg ∧
    CodeAt verifyImage VF_PC_decode_hmsg_fields CODE_decode_hmsg_fields ∧
    CodeAt verifyImage VF_PC_build_dp0_only CODE_build_dp0_only ∧
    CodeAt verifyImage VF_PC_unrank_wots CODE_unrank_wots ∧
    CodeAt verifyImage VF_PC_unrank_half CODE_unrank_half ∧
    CodeAt verifyImage VF_PC_load_le_bytes CODE_load_le_bytes ∧
    CodeAt verifyImage VF_PC_load_le_15 CODE_load_le_15 ∧
    CodeAt verifyImage VF_PC_divmod_limbs32 CODE_divmod_limbs32 ∧
    CodeAt verifyImage VF_PC_unpack_sig CODE_unpack_sig ∧
    CodeAt verifyImage VF_PC_bgs_verify CODE_bgs_verify ∧
    CodeAt verifyImage VF_PC_ht_verify CODE_ht_verify := by
  have whole : Placed verifyImage (CODE_vf_start ++ CODE_hout_node_c1 ++ CODE_hout_nodem ++ CODE_hash_merge_m ++ CODE_run_chain ++ CODE_rep_nodem ++ CODE_leaf_pos ++ CODE_divmod_144_nhtx ++ CODE_divmod_128_64 ++ CODE_unrank_cw ++ CODE_check_hmsg ++ CODE_decode_hmsg_fields ++ CODE_build_dp0_only ++ CODE_unrank_wots ++ CODE_unrank_half ++ CODE_load_le_bytes ++ CODE_load_le_15 ++ CODE_divmod_limbs32 ++ CODE_unpack_sig ++ CODE_bgs_verify ++ CODE_ht_verify) 1279 :=
    ⟨List.prefix_refl _, by simp only [List.length_append]; rfl⟩
  have p20 := peel whole VF_PC_ht_verify 1042 237 rfl rfl rfl (by decide)
  have p19 := peel p20.1 VF_PC_bgs_verify 815 227 rfl rfl rfl (by decide)
  have p18 := peel p19.1 VF_PC_unpack_sig 638 177 rfl rfl rfl (by decide)
  have p17 := peel p18.1 VF_PC_divmod_limbs32 622 16 rfl rfl rfl (by decide)
  have p16 := peel p17.1 VF_PC_load_le_15 579 43 rfl rfl rfl (by decide)
  have p15 := peel p16.1 VF_PC_load_le_bytes 568 11 rfl rfl rfl (by decide)
  have p14 := peel p15.1 VF_PC_unrank_half 553 15 rfl rfl rfl (by decide)
  have p13 := peel p14.1 VF_PC_unrank_wots 500 53 rfl rfl rfl (by decide)
  have p12 := peel p13.1 VF_PC_build_dp0_only 453 47 rfl rfl rfl (by decide)
  have p11 := peel p12.1 VF_PC_decode_hmsg_fields 333 120 rfl rfl rfl (by decide)
  have p10 := peel p11.1 VF_PC_check_hmsg 283 50 rfl rfl rfl (by decide)
  have p9 := peel p10.1 VF_PC_unrank_cw 251 32 rfl rfl rfl (by decide)
  have p8 := peel p9.1 VF_PC_divmod_128_64 233 18 rfl rfl rfl (by decide)
  have p7 := peel p8.1 VF_PC_divmod_144_nhtx 208 25 rfl rfl rfl (by decide)
  have p6 := peel p7.1 VF_PC_leaf_pos 201 7 rfl rfl rfl (by decide)
  have p5 := peel p6.1 VF_PC_rep_nodem 180 21 rfl rfl rfl (by decide)
  have p4 := peel p5.1 VF_PC_run_chain 135 45 rfl rfl rfl (by decide)
  have p3 := peel p4.1 VF_PC_hash_merge_m 115 20 rfl rfl rfl (by decide)
  have p2 := peel p3.1 VF_PC_hout_nodem 102 13 rfl rfl rfl (by decide)
  have p1 := peel p2.1 VF_PC_hout_node_c1 90 12 rfl rfl rfl (by decide)
  exact ⟨startBlock p1.1 (by decide), p1.2, p2.2, p3.2, p4.2, p5.2, p6.2, p7.2, p8.2, p9.2, p10.2, p11.2, p12.2, p13.2, p14.2, p15.2, p16.2, p17.2, p18.2, p19.2, p20.2⟩

theorem codeAt_VF_hout_node_c1 : CodeAt verifyImage VF_PC_hout_node_c1 CODE_hout_node_c1 :=
  verifyLayout.2.1
theorem codeAt_VF_hout_nodem : CodeAt verifyImage VF_PC_hout_nodem CODE_hout_nodem :=
  verifyLayout.2.2.1
theorem codeAt_VF_hash_merge_m : CodeAt verifyImage VF_PC_hash_merge_m CODE_hash_merge_m :=
  verifyLayout.2.2.2.1
theorem codeAt_VF_run_chain : CodeAt verifyImage VF_PC_run_chain CODE_run_chain :=
  verifyLayout.2.2.2.2.1
theorem codeAt_VF_leaf_pos : CodeAt verifyImage VF_PC_leaf_pos CODE_leaf_pos :=
  verifyLayout.2.2.2.2.2.2.1
theorem codeAt_VF_divmod_144_nhtx : CodeAt verifyImage VF_PC_divmod_144_nhtx CODE_divmod_144_nhtx :=
  verifyLayout.2.2.2.2.2.2.2.1
theorem codeAt_VF_divmod_128_64 : CodeAt verifyImage VF_PC_divmod_128_64 CODE_divmod_128_64 :=
  verifyLayout.2.2.2.2.2.2.2.2.1
theorem codeAt_VF_unrank_wots : CodeAt verifyImage VF_PC_unrank_wots CODE_unrank_wots :=
  verifyLayout.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem codeAt_VF_unrank_half : CodeAt verifyImage VF_PC_unrank_half CODE_unrank_half :=
  verifyLayout.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem codeAt_VF_bgs_verify : CodeAt verifyImage VF_PC_bgs_verify CODE_bgs_verify :=
  verifyLayout.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem codeAt_VF_ht_verify : CodeAt verifyImage VF_PC_ht_verify CODE_ht_verify :=
  verifyLayout.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

abbrev CORE_hout_nodem : BitVec 64 := 0x30#64
abbrev CORE_hash_merge_m : BitVec 64 := 0x64#64
abbrev CORE_run_chain : BitVec 64 := 0xb4#64
abbrev CORE_rep_nodem : BitVec 64 := 0x168#64

structure CoreAt (image : Image) (b : BitVec 64) : Prop where
  hout_node_c1 : CodeAt image b CODE_hout_node_c1
  hout_nodem : CodeAt image (b + CORE_hout_nodem) CODE_hout_nodem
  hash_merge_m : CodeAt image (b + CORE_hash_merge_m) CODE_hash_merge_m
  run_chain : CodeAt image (b + CORE_run_chain) CODE_run_chain
  rep_nodem : CodeAt image (b + CORE_rep_nodem) CODE_rep_nodem
theorem coreAt_SG : CoreAt signImage SG_PC_hout_node_c1 := ⟨codeAt_SG_hout_node_c1, codeAt_SG_hout_nodem, codeAt_SG_hash_merge_m, codeAt_SG_run_chain, codeAt_SG_rep_nodem⟩
abbrev FIELD_coefs : BitVec 64 := 0xc8#64
abbrev FIELD_poly_at : BitVec 64 := 0x208#64

structure FieldAt (image : Image) (b : BitVec 64) : Prop where
  mulmod : CodeAt image b CODE_mulmod
  coefs : CodeAt image (b + FIELD_coefs) CODE_coefs
  poly_at : CodeAt image (b + FIELD_poly_at) CODE_poly_at
theorem fieldAt_SG : FieldAt signImage SG_PC_mulmod := ⟨codeAt_SG_mulmod, codeAt_SG_coefs, codeAt_SG_poly_at⟩
abbrev WOTS_unrank_wots : BitVec 64 := 0x42c#64
abbrev WOTS_unrank_half : BitVec 64 := 0x500#64

structure WotsAt (image : Image) (b : BitVec 64) : Prop where
  divmod_128_64 : CodeAt image b CODE_divmod_128_64
  unrank_wots : CodeAt image (b + WOTS_unrank_wots) CODE_unrank_wots
  unrank_half : CodeAt image (b + WOTS_unrank_half) CODE_unrank_half
theorem wotsAt_VF : WotsAt verifyImage VF_PC_divmod_128_64 := ⟨codeAt_VF_divmod_128_64, codeAt_VF_unrank_wots, codeAt_VF_unrank_half⟩

def CallAt (image : Image) (pc target : BitVec 64) : Prop :=
  ∃ w off, CodeAt image pc [w] ∧ decodeInstruction w = some (.base (.JAL .x1 off)) ∧ pc + RiscvZkvm.Rv64.signExtend21 off = target

structure TreeEnt where
  core : BitVec 64
  field : BitVec 64
  leaf_pos : BitVec 64
  ht_leaf : BitVec 64
  ht_tree : BitVec 64

def CODE_ht_leaf_s0 : List (BitVec 32) := [
  0xf8010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32, 0x03613c23#32, 0x05813423#32,
  0x07b13023#32, 0x00050413#32, 0x00058493#32, 0x00060913#32, 0x00068993#32, 0x00070a13#32, 0x00078a93#32, 0x00080b13#32, 0x00000c13#32, 0x000012b7#32,
  0x60028293#32, 0x00001337#32, 0x78030313#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x00000d93#32, 0x00397513#32, 0x01600293#32, 0x02550533#32,
  0x01b50533#32, 0x00150513#32, 0x000b0593#32]
def CODE_ht_leaf_s1 : List (BitVec 32) := [
  0x00c41693#32, 0x01091293#32, 0x0056e6b3#32, 0x01cd9293#32, 0x0056e6b3#32, 0x06098463#32, 0x06d13423#32, 0x000012b7#32, 0x26028293#32, 0x003d9313#32,
  0x006282b3#32, 0x0002b383#32, 0x06713823#32, 0x407a8833#32, 0x07013c23#32, 0x00048713#32, 0x00000793#32, 0x00000893#32]
def CODE_ht_leaf_s2 : List (BitVec 32) := [
  0x005d9313#32, 0x006982b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x06813683#32, 0x00048713#32, 0x07813783#32, 0x07013803#32, 0x00000893#32]
def CODE_ht_leaf_s3 : List (BitVec 32) := [
  0x0180006f#32, 0x00048713#32, 0x00000793#32, 0x000a8813#32, 0x00000893#32]
def CODE_ht_leaf_s4 : List (BitVec 32) := [
  0x004d9293#32, 0x00001337#32, 0x61030313#32, 0x00530333#32, 0x00a33023#32, 0x00b33423#32, 0x01b612b3#32, 0x005c6c33#32, 0x001d8d93#32, 0xf34de8e3#32,
  0x00001537#32, 0x60050513#32, 0x10000313#32, 0x00c41393#32, 0x00736333#32, 0x01091393#32, 0x00736333#32, 0x028c1393#32, 0x00736333#32, 0x00653023#32,
  0x00953423#32, 0x00000293#32, 0x18000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32]
def CODE_ht_leaf_s5 : List (BitVec 32) := [
  0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04813c03#32, 0x06013d83#32,
  0x08010113#32, 0x00008067#32]
def CODE_ht_tree_s0 : List (BitVec 32) := [
  0xf9010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32, 0x03613c23#32, 0x05713023#32,
  0x05813423#32, 0x05913823#32, 0x00050413#32, 0x00058493#32, 0x00060913#32, 0x00068993#32, 0x00070a13#32, 0x00078a93#32, 0x00000b13#32, 0x003b7293#32,
  0x02029863#32, 0x002b5613#32, 0x0029d293#32, 0x00004bb7#32, 0x300b8b93#32, 0x00560e63#32, 0xe00b8b93#32, 0x00040513#32, 0x00048593#32, 0x008ab683#32,
  0x000b8713#32]
def CODE_ht_tree_s1 : List (BitVec 32) := [
  0x013b1e63#32, 0x000012b7#32, 0x36028293#32, 0x0002b503#32, 0x0082b583#32, 0x0102b603#32, 0x0300006f#32, 0x00000693#32, 0x014b1463#32, 0x070ab683#32,
  0x00040513#32, 0x00048593#32, 0x000b0613#32, 0x018ab703#32, 0x020ab783#32, 0xfff78793#32, 0x000b8813#32]
def CODE_ht_tree_s2 : List (BitVec 32) := [
  0x00050693#32, 0x00058713#32, 0x00060793#32, 0x000b0513#32, 0x068ab583#32]
def CODE_ht_tree_s3 : List (BitVec 32) := [
  0x000ab283#32, 0x40b282b3#32, 0x00100313#32, 0x00531333#32, 0x00a302b3#32, 0x00529293#32, 0x005902b3#32, 0x00d2b023#32, 0x00e2b423#32, 0x00f2b823#32,
  0x001b0b13#32, 0x008ab283#32, 0xf25b6ee3#32, 0x068abc03#32, 0x001c5c13#32, 0x000ab283#32, 0xfff28293#32, 0x00100c93#32, 0x005c9cb3#32, 0x00000b13#32,
  0x00000b93#32, 0x017c82b3#32, 0x00629293#32, 0x005902b3#32, 0x0002b603#32, 0x0082b683#32, 0x0102b703#32, 0x0202b783#32, 0x0282b803#32, 0x0302b883#32,
  0x20000513#32, 0x00c41293#32, 0x00556533#32, 0x010b9293#32, 0x00556533#32, 0x01cb1293#32, 0x00556533#32, 0x00048593#32]
def CODE_ht_tree_s4 : List (BitVec 32) := [
  0x00147293#32, 0x005b6663#32]
def CODE_ht_tree_s5 : List (BitVec 32) := [
  0x0080006f#32]
def CODE_ht_tree_s6 : List (BitVec 32) := [
  0x017c82b3#32, 0x00529293#32, 0x005902b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x001b8b93#32, 0xf98be4e3#32, 0x001cdc93#32, 0x000c8c13#32,
  0x001b0b13#32, 0x00100293#32, 0xf65c98e3#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32,
  0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32, 0x07010113#32, 0x00008067#32]

theorem _root_.ShrincsGolfCandidate.M167_2832.Machine.Rv.CodeAt.piece {image : Image} {base : BitVec 64} {code : List (BitVec 32)}
    (h : CodeAt image base code) (idx len : Nat) (hlen : idx + len ≤ code.length) :
    CodeAt image (base + BitVec.ofNat 64 (4 * idx)) ((code.drop idx).take len) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hl : ((code.drop idx).take len).length = len := by simp [List.length_take, List.length_drop]; omega
  have hpc : (base + BitVec.ofNat 64 (4 * idx)).toNat = base.toNat + 4 * idx := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * idx < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨by omega, by omega, by rw [hl]; omega, ?_⟩
  rw [hpc, show (base.toNat + 4 * idx - 0x1000) / 4 = (base.toNat - 0x1000) / 4 + idx by omega, ← List.drop_drop]
  obtain ⟨tail, ht⟩ := h4
  rw [← ht, List.drop_append_of_le_length (by omega)]
  exact (List.take_prefix len (code.drop idx)).trans (List.prefix_append _ _)

structure TreeAt (image : Image) (E : TreeEnt) : Prop where
  core : CoreAt image E.core
  field : FieldAt image E.field
  leaf_pos : CodeAt image E.leaf_pos CODE_leaf_pos
  ht_leaf_s0 : CodeAt image (E.ht_leaf + 0x0#64) CODE_ht_leaf_s0
  ht_leaf_c0 : CallAt image (E.ht_leaf + 0x84#64) (E.field + FIELD_poly_at)
  ht_leaf_s1 : CodeAt image (E.ht_leaf + 0x88#64) CODE_ht_leaf_s1
  ht_leaf_c1 : CallAt image (E.ht_leaf + 0xd0#64) (E.core + CORE_run_chain)
  ht_leaf_s2 : CodeAt image (E.ht_leaf + 0xd4#64) CODE_ht_leaf_s2
  ht_leaf_c2 : CallAt image (E.ht_leaf + 0xfc#64) (E.core + CORE_run_chain)
  ht_leaf_s3 : CodeAt image (E.ht_leaf + 0x100#64) CODE_ht_leaf_s3
  ht_leaf_c3 : CallAt image (E.ht_leaf + 0x114#64) (E.core + CORE_run_chain)
  ht_leaf_s4 : CodeAt image (E.ht_leaf + 0x118#64) CODE_ht_leaf_s4
  ht_leaf_c4 : CallAt image (E.ht_leaf + 0x180#64) (E.core + CORE_hout_nodem)
  ht_leaf_s5 : CodeAt image (E.ht_leaf + 0x184#64) CODE_ht_leaf_s5
  ht_tree_s0 : CodeAt image (E.ht_tree + 0x0#64) CODE_ht_tree_s0
  ht_tree_c0 : CallAt image (E.ht_tree + 0x7c#64) (E.field + FIELD_coefs)
  ht_tree_s1 : CodeAt image (E.ht_tree + 0x80#64) CODE_ht_tree_s1
  ht_tree_c1 : CallAt image (E.ht_tree + 0xc4#64) (E.ht_leaf)
  ht_tree_s2 : CodeAt image (E.ht_tree + 0xc8#64) CODE_ht_tree_s2
  ht_tree_c2 : CallAt image (E.ht_tree + 0xdc#64) (E.leaf_pos)
  ht_tree_s3 : CodeAt image (E.ht_tree + 0xe0#64) CODE_ht_tree_s3
  ht_tree_c3 : CallAt image (E.ht_tree + 0x178#64) (E.core + CORE_hash_merge_m)
  ht_tree_s4 : CodeAt image (E.ht_tree + 0x17c#64) CODE_ht_tree_s4
  ht_tree_c4 : CallAt image (E.ht_tree + 0x184#64) (E.core + CORE_rep_nodem)
  ht_tree_s5 : CodeAt image (E.ht_tree + 0x188#64) CODE_ht_tree_s5
  ht_tree_c5 : CallAt image (E.ht_tree + 0x18c#64) (E.core + CORE_hout_nodem)
  ht_tree_s6 : CodeAt image (E.ht_tree + 0x190#64) CODE_ht_tree_s6
def entSG : TreeEnt := ⟨SG_PC_hout_node_c1, SG_PC_mulmod, SG_PC_leaf_pos, SG_PC_ht_leaf, SG_PC_ht_tree⟩
theorem treeAt_SG : TreeAt signImage entSG := ⟨coreAt_SG, fieldAt_SG, codeAt_SG_leaf_pos,
  (by
    have h := codeAt_SG_ht_leaf.piece 0 33 (by decide +kernel)
    exact h),
  ⟨0xf0dff0ef#32, _, codeAt_SG_ht_leaf.piece 33 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 34 18 (by decide +kernel)
    exact h),
  ⟨0xbb1ff0ef#32, _, codeAt_SG_ht_leaf.piece 52 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 53 10 (by decide +kernel)
    exact h),
  ⟨0xb85ff0ef#32, _, codeAt_SG_ht_leaf.piece 63 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 64 5 (by decide +kernel)
    exact h),
  ⟨0xb6dff0ef#32, _, codeAt_SG_ht_leaf.piece 69 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 70 26 (by decide +kernel)
    exact h),
  ⟨0xa7dff0ef#32, _, codeAt_SG_ht_leaf.piece 96 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 97 12 (by decide +kernel)
    exact h),
  (by
    have h := codeAt_SG_ht_tree.piece 0 31 (by decide +kernel)
    exact h),
  ⟨0xc21ff0ef#32, _, codeAt_SG_ht_tree.piece 31 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 32 17 (by decide +kernel)
    exact h),
  ⟨0xd89ff0ef#32, _, codeAt_SG_ht_tree.piece 49 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 50 5 (by decide +kernel)
    exact h),
  ⟨0xd55ff0ef#32, _, codeAt_SG_ht_tree.piece 55 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 56 38 (by decide +kernel)
    exact h),
  ⟨0x905ff0ef#32, _, codeAt_SG_ht_tree.piece 94 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 95 2 (by decide +kernel)
    exact h),
  ⟨0x9fdff0ef#32, _, codeAt_SG_ht_tree.piece 97 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 98 1 (by decide +kernel)
    exact h),
  ⟨0x8bdff0ef#32, _, codeAt_SG_ht_tree.piece 99 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 100 26 (by decide +kernel)
    exact h)⟩

end ShrincsGolfCandidate.S2795.Machine.Img
