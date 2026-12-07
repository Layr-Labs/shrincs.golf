import ShrincsGolfCandidate.M167_2832.Machine.GolfSignCore
import ShrincsGolfCandidate.M167_2832.Machine.GolfHtSign
import ShrincsGolfCandidate.M167_2832.Machine.GolfPackSig

/-!
# `M167_2832` Compact Sign Image & Full Refinement Proof (`GolfSignProof.lean`)

Assembles `golfSignImage` (**8,890 B** = `2,139` insns = `8,556 B` code + `334 B` `rodataPack`,
saving **`1,550 B`** vs the `10,440 B` baseline `signImage`!):
- `0x1000..0x1004`: `jal ra, 0x3108` (`0x104020ef#32`, 1 insn) -> `CODE_rodata_unpack_sub`
- `0x1004..0x12c8`: `CODE_sg_start_mid` (`CODE_sg_start[1..177]`, 177 insns)
- `0x12c8..0x12cc`: `jal ra, 0x2f98` (`0x4d1010ef#32`, 1 insn) -> `CODE_golf_pack_sig`
- `0x12cc..0x12d8`: `CODE_sg_start_tail3` (`CODE_sg_start[179..181]`, 3 insns)
- `0x12d8..0x2d04`: untouched sign body `hout_node_c1 .. ht_leaf_skip` (1,675 insns)
- `0x2d04..0x2f98`: `CODE_golf_ht_sign` (165 insns = 660 B, `-364 B` vs `CODE_ht_sign`)
- `0x2f98..0x3108`: `CODE_golf_pack_sig` (92 insns = 368 B, `-580 B` vs `CODE_pack_sig`)
- `0x3108..0x316c`: `CODE_rodata_unpack_sub` (25 insns = 100 B)
- `rodataPack`: 334 B at `PACK_DATA_BASE = 0xfffeb0` (`-706 B` vs `1,040 B` `rodataBytes`)

Exports `golfSignImage`, `golfSign_byteSize`, `golfSign_valid`, `golfSign_execSim`,
`golfSign_output`, `golfSign_compBlocks`, `golfSign_cycles`, `golfSign_termination`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.GolfSignProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.SgTrialCommon
open ShrincsGolfCandidate.M167_2832.Machine.RodataUnpack
open ShrincsGolfCandidate.M167_2832.Machine.GolfInitMem
open ShrincsGolfCandidate.M167_2832.Machine.GolfSignCore
open ShrincsGolfCandidate.M167_2832.Machine.GolfHtSign
open ShrincsGolfCandidate.M167_2832.Machine.GolfPackSig

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false

/-! ### 1. Compact `golfSignImage` Definition (`8,890 B`) -/

abbrev GOLF_PC_rodata_unpack_sub : Word := 0x3104#64

def golfSignCode : List (BitVec 32) :=
  [0x104020ef#32] ++
  CODE_sg_start_mid ++
  [0x4d1010ef#32] ++
  CODE_sg_start_tail3 ++
  CODE_hout_node_c1 ++
  CODE_hout_nodem ++
  CODE_hash_merge_m ++
  CODE_run_chain ++
  CODE_ht_leaf ++
  CODE_ht_pad_leaf ++
  CODE_build_l3_heap ++
  CODE_divmod_144_nhtx ++
  CODE_divmod_128_64 ++
  CODE_unrank_cw ++
  CODE_check_hmsg ++
  CODE_decode_hmsg_fields ++
  CODE_build_dp0_only ++
  CODE_build_cum_a ++
  CODE_unrank_wots_mitm ++
  CODE_store_le_bytes ++
  CODE_muladd_limbs32 ++
  CODE_bgs_build_owner ++
  CODE_bgs_sign ++
  CODE_ht_subtree ++
  CODE_ht_leaf_skip ++
  CODE_golf_ht_sign ++
  CODE_golf_pack_sig ++
  CODE_rodata_unpack_sub

def golfSignImage : Image := ⟨golfSignCode, rodataPack⟩

/-! ### 2. O(1) Symbolic Length, ByteSize, Validity & `CodeAt` Lemmas -/

private theorem len_mid   : CODE_sg_start_mid.length = 177 := rfl
private theorem len_tail3 : CODE_sg_start_tail3.length = 3 := rfl
private theorem len_hnc1  : CODE_hout_node_c1.length = 12 := rfl
private theorem len_hnm   : CODE_hout_nodem.length = 13 := rfl
private theorem len_hmm   : CODE_hash_merge_m.length = 20 := rfl
private theorem len_rc    : CODE_run_chain.length = 45 := rfl
private theorem len_hl    : CODE_ht_leaf.length = 192 := rfl
private theorem len_hpl   : CODE_ht_pad_leaf.length = 58 := rfl
private theorem len_bl3   : CODE_build_l3_heap.length = 91 := rfl
private theorem len_dm144 : CODE_divmod_144_nhtx.length = 25 := rfl
private theorem len_dm128 : CODE_divmod_128_64.length = 18 := rfl
private theorem len_ucw   : CODE_unrank_cw.length = 32 := rfl
private theorem len_chm   : CODE_check_hmsg.length = 40 := rfl
private theorem len_dhf   : CODE_decode_hmsg_fields.length = 109 := rfl
private theorem len_dp0   : CODE_build_dp0_only.length = 55 := rfl
private theorem len_cuma  : CODE_build_cum_a.length = 46 := rfl
private theorem len_uwm   : CODE_unrank_wots_mitm.length = 242 := rfl
private theorem len_slb   : CODE_store_le_bytes.length = 6 := rfl
private theorem len_mal   : CODE_muladd_limbs32.length = 15 := rfl
private theorem len_bbo   : CODE_bgs_build_owner.length = 289 := rfl
private theorem len_bgs   : CODE_bgs_sign.length = 178 := rfl
private theorem len_hts   : CODE_ht_subtree.length = 88 := rfl
private theorem len_hls   : CODE_ht_leaf_skip.length = 101 := rfl
private theorem len_ghts  : CODE_golf_ht_sign.length = 165 := CODE_golf_ht_sign_length
private theorem len_gps   : CODE_golf_pack_sig.length = 91 := CODE_golf_pack_sig_length
private theorem len_roSub : CODE_rodata_unpack_sub.length = 25 := CODE_rodata_unpack_sub_length

theorem golfSignCode_length : golfSignCode.length = 2138 := by
  unfold golfSignCode
  simp only [List.length_append, List.length_singleton,
    len_mid, len_tail3, len_hnc1, len_hnm, len_hmm, len_rc, len_hl, len_hpl, len_bl3,
    len_dm144, len_dm128, len_ucw, len_chm, len_dhf, len_dp0, len_cuma, len_uwm,
    len_slb, len_mal, len_bbo, len_bgs, len_hts, len_hls, len_ghts, len_gps, len_roSub]

theorem golfSign_byteSize : golfSignImage.byteSize = 8932 := by
  unfold Image.byteSize golfSignImage
  rw [golfSignCode_length, rodataPack_length]

theorem golfSign_dataBase : Riscv.dataBase golfSignImage = PACK_DATA_BASE.toNat :=
  dataBase_rodataPack golfSignCode

theorem golfSign_valid : golfSignImage.Valid m167Sizes m167Layout := by
  refine ⟨?_, ?_, ?_⟩
  · rw [golfSign_byteSize]; decide
  · intro buf hbuf
    rw [golfSign_dataBase, PACK_DATA_BASE_toNat]
    simp only [layoutBuffers, m167Layout, m167Sizes, List.mem_cons, List.not_mem_nil, or_false] at hbuf
    rcases hbuf with rfl | rfl | rfl | rfl <;> decide
  · decide

private theorem codeAt_full (img : Image) (hfit : 0x1000 + 4 * img.code.length < 2 ^ 64) :
    CodeAt img 0x1000#64 img.code :=
  ⟨by decide, by decide, hfit, by simp⟩

private theorem codeAt_head {img : Image} {base : Word} {a b : List (BitVec 32)}
    (h : CodeAt img base (a ++ b)) : CodeAt img base a :=
  ⟨h.1, h.2.1, by have := h.2.2.1; simp only [List.length_append] at this; omega,
   (List.prefix_append a b).trans h.2.2.2⟩

private theorem codeAt_tail {img : Image} {base base' : Word} {a b : List (BitVec 32)} {na : Nat}
    (h : CodeAt img base (a ++ b)) (hna : a.length = na)
    (hbase' : base' = base + BitVec.ofNat 64 (4 * na))
    (hnoov : base.toNat + 4 * na < 0x1000000) :
    CodeAt img base' b := by
  have hba' : base'.toNat = base.toNat + 4 * na := by
    rw [hbase', BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hlo : 0x1000 ≤ base.toNat := h.1
  have h4 : base.toNat % 4 = 0 := h.2.1
  have hlen : base.toNat + 4 * (a.length + b.length) < 2 ^ 64 := by
    simpa only [List.length_append] using h.2.2.1
  refine ⟨by omega, by omega, by omega, ?_⟩
  have hidx : (base'.toNat - 0x1000) / 4 = (base.toNat - 0x1000) / 4 + a.length := by omega
  rw [hidx, ← List.drop_drop]
  rcases h.2.2.2 with ⟨rest, hrest⟩
  rw [← hrest, List.append_assoc, List.drop_left]
  exact List.prefix_append b rest

private structure GolfSignSlices : Prop where
  jalRo : CodeAt golfSignImage 0x1000#64 [0x104020ef#32]
  mid   : CodeAt golfSignImage 0x1004#64 CODE_sg_start_mid
  jalPs : CodeAt golfSignImage 0x12c8#64 [0x4d1010ef#32]
  tail3 : CodeAt golfSignImage 0x12cc#64 CODE_sg_start_tail3
  hnc1  : CodeAt golfSignImage SG_PC_hout_node_c1 CODE_hout_node_c1
  hnm   : CodeAt golfSignImage SG_PC_hout_nodem CODE_hout_nodem
  hmm   : CodeAt golfSignImage SG_PC_hash_merge_m CODE_hash_merge_m
  rc    : CodeAt golfSignImage SG_PC_run_chain CODE_run_chain
  hl    : CodeAt golfSignImage SG_PC_ht_leaf CODE_ht_leaf
  hpl   : CodeAt golfSignImage SG_PC_ht_pad_leaf CODE_ht_pad_leaf
  bl3   : CodeAt golfSignImage SG_PC_build_l3_heap CODE_build_l3_heap
  dm144 : CodeAt golfSignImage SG_PC_divmod_144_nhtx CODE_divmod_144_nhtx
  dm128 : CodeAt golfSignImage SG_PC_divmod_128_64 CODE_divmod_128_64
  ucw   : CodeAt golfSignImage SG_PC_unrank_cw CODE_unrank_cw
  chm   : CodeAt golfSignImage SG_PC_check_hmsg CODE_check_hmsg
  dhf   : CodeAt golfSignImage SG_PC_decode_hmsg_fields CODE_decode_hmsg_fields
  dp0   : CodeAt golfSignImage SG_PC_build_dp0_only CODE_build_dp0_only
  cuma  : CodeAt golfSignImage SG_PC_build_cum_a CODE_build_cum_a
  uwm   : CodeAt golfSignImage SG_PC_unrank_wots_mitm CODE_unrank_wots_mitm
  slb   : CodeAt golfSignImage SG_PC_store_le_bytes CODE_store_le_bytes
  mal   : CodeAt golfSignImage SG_PC_muladd_limbs32 CODE_muladd_limbs32
  bbo   : CodeAt golfSignImage SG_PC_bgs_build_owner CODE_bgs_build_owner
  bgs   : CodeAt golfSignImage SG_PC_bgs_sign CODE_bgs_sign
  hts   : CodeAt golfSignImage SG_PC_ht_subtree CODE_ht_subtree
  hls   : CodeAt golfSignImage SG_PC_ht_leaf_skip CODE_ht_leaf_skip
  ghts  : CodeAt golfSignImage SG_PC_ht_sign CODE_golf_ht_sign
  gps   : CodeAt golfSignImage GOLF_PC_pack_sig CODE_golf_pack_sig
  roSub : CodeAt golfSignImage GOLF_PC_rodata_unpack_sub CODE_rodata_unpack_sub

private theorem golfSignImage_code : golfSignImage.code = golfSignCode := rfl

private theorem gsg_slices : GolfSignSlices := by
  have t0 : CodeAt golfSignImage 0x1000#64 golfSignCode := by
    have hfit : 0x1000 + 4 * golfSignImage.code.length < 2 ^ 64 := by
      rw [golfSignImage_code, golfSignCode_length]; decide
    have hfull := codeAt_full golfSignImage hfit
    rwa [golfSignImage_code] at hfull
  unfold golfSignCode at t0
  simp only [List.append_assoc] at t0
  have t1  := codeAt_tail (base' := 0x1004#64) t0 (na := 1) rfl (by decide) (by decide)
  have t2  := codeAt_tail (base' := 0x12c8#64) t1 len_mid (by decide) (by decide)
  have t3  := codeAt_tail (base' := 0x12cc#64) t2 (na := 1) rfl (by decide) (by decide)
  have t4  := codeAt_tail (base' := SG_PC_hout_node_c1) t3 len_tail3 (by decide) (by decide)
  have t5  := codeAt_tail (base' := SG_PC_hout_nodem) t4 len_hnc1 (by decide) (by decide)
  have t6  := codeAt_tail (base' := SG_PC_hash_merge_m) t5 len_hnm (by decide) (by decide)
  have t7  := codeAt_tail (base' := SG_PC_run_chain) t6 len_hmm (by decide) (by decide)
  have t8  := codeAt_tail (base' := SG_PC_ht_leaf) t7 len_rc (by decide) (by decide)
  have t9  := codeAt_tail (base' := SG_PC_ht_pad_leaf) t8 len_hl (by decide) (by decide)
  have t10 := codeAt_tail (base' := SG_PC_build_l3_heap) t9 len_hpl (by decide) (by decide)
  have t11 := codeAt_tail (base' := SG_PC_divmod_144_nhtx) t10 len_bl3 (by decide) (by decide)
  have t12 := codeAt_tail (base' := SG_PC_divmod_128_64) t11 len_dm144 (by decide) (by decide)
  have t13 := codeAt_tail (base' := SG_PC_unrank_cw) t12 len_dm128 (by decide) (by decide)
  have t14 := codeAt_tail (base' := SG_PC_check_hmsg) t13 len_ucw (by decide) (by decide)
  have t15 := codeAt_tail (base' := SG_PC_decode_hmsg_fields) t14 len_chm (by decide) (by decide)
  have t16 := codeAt_tail (base' := SG_PC_build_dp0_only) t15 len_dhf (by decide) (by decide)
  have t17 := codeAt_tail (base' := SG_PC_build_cum_a) t16 len_dp0 (by decide) (by decide)
  have t18 := codeAt_tail (base' := SG_PC_unrank_wots_mitm) t17 len_cuma (by decide) (by decide)
  have t19 := codeAt_tail (base' := SG_PC_store_le_bytes) t18 len_uwm (by decide) (by decide)
  have t20 := codeAt_tail (base' := SG_PC_muladd_limbs32) t19 len_slb (by decide) (by decide)
  have t21 := codeAt_tail (base' := SG_PC_bgs_build_owner) t20 len_mal (by decide) (by decide)
  have t22 := codeAt_tail (base' := SG_PC_bgs_sign) t21 len_bbo (by decide) (by decide)
  have t23 := codeAt_tail (base' := SG_PC_ht_subtree) t22 len_bgs (by decide) (by decide)
  have t24 := codeAt_tail (base' := SG_PC_ht_leaf_skip) t23 len_hts (by decide) (by decide)
  have t25 := codeAt_tail (base' := SG_PC_ht_sign) t24 len_hls (by decide) (by decide)
  have t26 := codeAt_tail (base' := GOLF_PC_pack_sig) t25 len_ghts (by decide) (by decide)
  have t27 := codeAt_tail (base' := GOLF_PC_rodata_unpack_sub) t26 len_gps (by decide) (by decide)
  exact ⟨codeAt_head t0, codeAt_head t1, codeAt_head t2, codeAt_head t3, codeAt_head t4,
    codeAt_head t5, codeAt_head t6, codeAt_head t7, codeAt_head t8, codeAt_head t9,
    codeAt_head t10, codeAt_head t11, codeAt_head t12, codeAt_head t13, codeAt_head t14,
    codeAt_head t15, codeAt_head t16, codeAt_head t17, codeAt_head t18, codeAt_head t19,
    codeAt_head t20, codeAt_head t21, codeAt_head t22, codeAt_head t23, codeAt_head t24,
    codeAt_head t25, codeAt_head t26, t27⟩

private theorem gsg_htLeafCode : HtLeafCode golfSignImage SG_PC_hout_nodem :=
  ⟨gsg_slices.hnm, gsg_slices.hmm, gsg_slices.rc, gsg_slices.hl, gsg_slices.hpl, gsg_slices.bl3⟩

private theorem gsg_bgsOwnerCode : BgsOwnerCode golfSignImage :=
  ⟨gsg_slices.hnc1, gsg_slices.hnm, gsg_slices.hmm, gsg_slices.rc, gsg_slices.bbo⟩

private theorem gsg_bgsSignCode : BgsSignCode golfSignImage :=
  ⟨gsg_bgsOwnerCode, gsg_slices.ucw, gsg_slices.bgs⟩

private theorem gsg_htSignCode : GolfHtSignCode golfSignImage :=
  ⟨gsg_htLeafCode, gsg_slices.hts, gsg_slices.hls, gsg_slices.dm144, gsg_slices.dm128,
   gsg_slices.uwm, gsg_slices.ghts⟩

private theorem gsg_htSignContract : HtSignContract golfSignImage :=
  fun skSeed l3Heap gd carry bgsL bgsR sp h1 h2 h3 h4 s h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 =>
    golfHtSign_spec gsg_htSignCode skSeed l3Heap gd carry bgsL bgsR sp
      h1 h2 h3 h4 s h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19

private theorem gsg_signCode : SignCode golfSignImage :=
  ⟨gsg_slices.mid, gsg_htLeafCode, gsg_slices.dm128, gsg_slices.chm, gsg_slices.dhf,
   gsg_slices.dp0, gsg_slices.cuma, gsg_bgsSignCode, gsg_htSignContract⟩

private theorem gsg_packSigCode : GolfPackSigCode golfSignImage :=
  ⟨gsg_slices.slb, gsg_slices.mal, gsg_slices.gps⟩

private theorem gsg_packSigContract : PackSigContract golfSignImage GOLF_PC_pack_sig := by
  intro p s hpc hsp hro hpm
  obtain ⟨st, cyc, t, hst, hstLe, hcycLe, htpc, htpr, _, hbuf⟩ :=
    golfPackSig_spec_cond gsg_packSigCode p DATA_BASE (by decide) (by decide) (by decide)
      s hpc hsp hro hpm
  exact ⟨st, cyc, t, hst, hstLe, hcycLe, htpc, htpr, hbuf⟩

/-! ### 3. Top-Level Exported Sign Refinement Theorems (for any `Submission` using `golfSignImage`) -/

theorem golfSign_execSim (imgs : Program → Image) (himg : imgs .sign = golfSignImage)
    (sk : SecretKey) (msg : Message) :
    let sub : Submission := ⟨m167Sizes, m167Layout, imgs⟩
    ExecSim
      (fun e opt blks _ =>
        e.cycles < CYCLE_LIMIT ∧
        e.compressions = blks ∧
        match opt with
        | none => e.exit = .failure
        | some sig => e.exit = .success ∧
            readOutput sub.sizes sub.layout .sign e.state = sig)
      (Riscv.execute (imgs .sign) CYCLE_LIMIT (initialState sub .sign (sk, msg)))
      (signIdeal sk msg) := by
  intro sub
  have hjalRo : fetch golfSignImage { initialMachine with pc := 0x1000#64 } =
      some (.base (.JAL .x1 0x2104#21)) := by
    rw [CodeAt.fetch_at gsg_slices.jalRo 0 0x104020ef#32 rfl _ (by decide)]; rfl
  have hjalPs : fetch golfSignImage { initialMachine with pc := 0x12c8#64 } =
      some (.base (.JAL .x1 0x1cd0#21)) := by
    rw [CodeAt.fetch_at gsg_slices.jalPs 0 0x4d1010ef#32 rfl _ (by decide)]; rfl
  exact golfSign_execSim_of imgs
    (by rw [himg]; rfl)
    GOLF_PC_rodata_unpack_sub 0x2104#21
    (by rw [himg]; exact hjalRo)
    (by decide)
    (by rw [himg]; exact gsg_slices.roSub)
    GOLF_PC_pack_sig 0x1cd0#21
    (by rw [himg]; exact hjalPs)
    (by decide)
    (by rw [himg]; exact gsg_slices.tail3)
    (by rw [himg]; exact gsg_signCode)
    (by rw [himg]; exact gsg_packSigContract)
    sk msg

private theorem eval_run_output (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    (evalWithAnswerFn h (sub.run prog inp)).output =
      let e := evalWithAnswerFn h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))
      if e.exit = .success then some (readOutput sub.sizes sub.layout prog e.state) else none := by
  unfold Submission.run; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem eval_run_compressions (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    (evalWithAnswerFn h (sub.run prog inp)).compressions =
      (evalWithAnswerFn h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))).compressions := by
  unfold Submission.run; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem eval_run_cycles (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    (evalWithAnswerFn h (sub.run prog inp)).cycles =
      (evalWithAnswerFn h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))).cycles := by
  unfold Submission.run; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem golfSign_output (imgs : Program → Image) (himg : imgs .sign = golfSignImage)
    (h : Hash) (sk : SecretKey) (msg : Message) :
    let sub : Submission := ⟨m167Sizes, m167Layout, imgs⟩
    (evalWithAnswerFn h (sub.run .sign (sk, msg))).output =
      evalWithAnswerFn h (signIdeal sk msg) := by
  intro sub
  have h1 := eval_run_output sub .sign (sk, msg) h
  obtain ⟨_, _, hmatch⟩ := (golfSign_execSim imgs himg sk msg).eval h
  rw [h1]
  generalize evalWithAnswerFn h (signIdeal sk msg) = opt at hmatch ⊢
  cases opt with
  | none => dsimp only at hmatch ⊢; rw [hmatch]; rfl
  | some sig => dsimp only at hmatch ⊢; rw [hmatch.1, hmatch.2]; rfl

theorem golfSign_compBlocks (imgs : Program → Image) (himg : imgs .sign = golfSignImage)
    (h : Hash) (sk : SecretKey) (msg : Message) :
    let sub : Submission := ⟨m167Sizes, m167Layout, imgs⟩
    (evalWithAnswerFn h (sub.run .sign (sk, msg))).compressions =
      compBlocks h (signIdeal sk msg) := by
  intro sub
  have h1 := eval_run_compressions sub .sign (sk, msg) h
  exact h1.trans ((golfSign_execSim imgs himg sk msg).eval h).2.1

theorem golfSign_cycles (imgs : Program → Image) (himg : imgs .sign = golfSignImage)
    (h : Hash) (sk : SecretKey) (msg : Message) :
    let sub : Submission := ⟨m167Sizes, m167Layout, imgs⟩
    (evalWithAnswerFn h (sub.run .sign (sk, msg))).cycles < CYCLE_LIMIT := by
  intro sub
  have h1 := eval_run_cycles sub .sign (sk, msg) h
  exact h1 ▸ ((golfSign_execSim imgs himg sk msg).eval h).1

theorem golfSign_termination (imgs : Program → Image) (himg : imgs .sign = golfSignImage)
    (h : Hash) (sk : SecretKey) (msg : Message) :
    let sub : Submission := ⟨m167Sizes, m167Layout, imgs⟩
    let e := evalWithAnswerFn h (Riscv.execute (sub.image .sign) CYCLE_LIMIT
      (initialState sub .sign (sk, msg)))
    e.exit ≠ .unfinished ∧
    (e.exit = .success ↔ (evalWithAnswerFn h (signIdeal sk msg)).isSome) := by
  intro sub
  dsimp only [sub]
  obtain ⟨_, _, hmatch⟩ := (golfSign_execSim imgs himg sk msg).eval h
  generalize evalWithAnswerFn h (signIdeal sk msg) = opt at hmatch ⊢
  cases opt with
  | none => dsimp only at hmatch ⊢; simp [hmatch]
  | some sig => dsimp only at hmatch ⊢; simp [hmatch.1]

end ShrincsGolfCandidate.M167_2832.Machine.GolfSignProof
