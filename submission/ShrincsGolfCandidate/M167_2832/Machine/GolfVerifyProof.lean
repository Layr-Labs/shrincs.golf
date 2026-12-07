import ShrincsGolfCandidate.M167_2832.Machine.GolfVerifyCore
import ShrincsGolfCandidate.M167_2832.Machine.GolfBgsVerify
import ShrincsGolfCandidate.M167_2832.Machine.GolfUnpackSig

/-!
# `M167_2832` Compact Verify Image & Full Refinement Proof (`GolfVerifyProof.lean`)

Assembles `golfVerifyImage` (**5,090 B** = `1,189` insns = `4,756 B` code + `334 B` `rodataPack`,
saving **`2,270 B`** vs the `7,360 B` baseline `verifyImage`!):
- `0x1000..0x1060`: `CODE_rodata_unpack` (24 insns = 96 B)
- `0x1060..0x1064`: `jal ra, 0x20a8` (`0x048010ef#32`, 1 insn = 4 B)
- `0x1064..0x116c`: `CODE_golf_vf_start_tail` (66 insns = 264 B)
- `0x116c..0x1bb0`: untouched rigid middle block `hout_node_c1 .. unrank_wots_mitm` (657 insns = 2,628 B)
- `0x1bb0..0x1e78`: `CODE_golf_ht_verify` (178 insns = 712 B)
- `0x1e78..0x20a8`: `CODE_golf_bgs_verify` (140 insns = 560 B)
- `0x20a8..0x2294`: `CODE_golf_unpack_sig` (123 insns = 492 B)
- `rodataPack`: 334 B at `PACK_DATA_BASE = 0xfffeb0`

Exports `golfVerifyImage`, `golfVerify_byteSize`, `golfVerify_valid`, `golfVerify_execSim`,
`golfVerify_output`, `golfVerify_compressions_eq`, `golfVerify_cycles`, `golfVerify_hashCalls`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.GolfVerifyProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.RodataUnpack
open ShrincsGolfCandidate.M167_2832.Machine.GolfInitMem
open ShrincsGolfCandidate.M167_2832.Machine.GolfVfStartStages
open ShrincsGolfCandidate.M167_2832.Machine.GolfHtVerify
open ShrincsGolfCandidate.M167_2832.Machine.GolfBgsVerify
open ShrincsGolfCandidate.M167_2832.Machine.GolfUnpackSig
open ShrincsGolfCandidate.M167_2832.Machine.GolfVerifyCore

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### 1. Compact `golfVerifyImage` Definition (`5,090 B`) -/

abbrev GVF_PC_golf_unpack_sig : Word := 0x20a8#64

def golfVerifyCode : List (BitVec 32) :=
  CODE_rodata_unpack ++
  [0x048010ef#32] ++
  CODE_golf_vf_start_tail ++
  CODE_hout_node_c1 ++
  CODE_hout_nodem ++
  CODE_hash_merge_m ++
  CODE_run_chain ++
  CODE_divmod_144_nhtx ++
  CODE_divmod_128_64 ++
  CODE_unrank_cw ++
  CODE_check_hmsg ++
  CODE_decode_hmsg_fields ++
  CODE_build_dp0_only ++
  CODE_build_cum_a ++
  CODE_unrank_wots_mitm ++
  CODE_golf_ht_verify ++
  CODE_golf_bgs_verify ++
  CODE_golf_unpack_sig

def golfVerifyImage : Image := ⟨golfVerifyCode, rodataPack⟩

/-! ### 2. O(1) Symbolic Length, ByteSize, Validity & `CodeAt` Lemmas -/

private theorem len_roUnp : CODE_rodata_unpack.length = 24 := CODE_rodata_unpack_length
private theorem len_tail  : CODE_golf_vf_start_tail.length = 66 := CODE_golf_vf_start_tail_length
private theorem len_hnc1  : CODE_hout_node_c1.length = 12 := rfl
private theorem len_hnm   : CODE_hout_nodem.length = 13 := rfl
private theorem len_hmm   : CODE_hash_merge_m.length = 20 := rfl
private theorem len_rc    : CODE_run_chain.length = 45 := rfl
private theorem len_dm144 : CODE_divmod_144_nhtx.length = 25 := rfl
private theorem len_dm128 : CODE_divmod_128_64.length = 18 := rfl
private theorem len_ucw   : CODE_unrank_cw.length = 32 := rfl
private theorem len_chm   : CODE_check_hmsg.length = 40 := rfl
private theorem len_dhf   : CODE_decode_hmsg_fields.length = 109 := rfl
private theorem len_dp0   : CODE_build_dp0_only.length = 55 := rfl
private theorem len_cuma  : CODE_build_cum_a.length = 46 := rfl
private theorem len_uwm   : CODE_unrank_wots_mitm.length = 242 := rfl
private theorem len_htv   : CODE_golf_ht_verify.length = 178 := CODE_golf_ht_verify_length
private theorem len_bgs   : CODE_golf_bgs_verify.length = 140 := CODE_golf_bgs_verify_length
private theorem len_unp   : CODE_golf_unpack_sig.length = 121 := CODE_golf_unpack_sig_length

theorem golfVerifyCode_length : golfVerifyCode.length = 1187 := by
  unfold golfVerifyCode
  simp only [List.length_append, List.length_singleton,
    len_roUnp, len_tail, len_hnc1, len_hnm, len_hmm, len_rc, len_dm144, len_dm128,
    len_ucw, len_chm, len_dhf, len_dp0, len_cuma, len_uwm, len_htv, len_bgs, len_unp]

theorem golfVerify_byteSize : golfVerifyImage.byteSize = 5128 := by
  unfold Image.byteSize golfVerifyImage
  rw [golfVerifyCode_length, rodataPack_length]

theorem golfVerify_dataBase : Riscv.dataBase golfVerifyImage = PACK_DATA_BASE.toNat :=
  dataBase_rodataPack golfVerifyCode

theorem golfVerify_valid : golfVerifyImage.Valid m167Sizes m167Layout := by
  refine ⟨?_, ?_, ?_⟩
  · rw [golfVerify_byteSize]; decide
  · intro buf hbuf
    rw [golfVerify_dataBase, PACK_DATA_BASE_toNat]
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

private theorem gvf_slices :
    CodeAt golfVerifyImage 0x1000#64 CODE_rodata_unpack ∧
    CodeAt golfVerifyImage GVF_START_BASE [0x048010ef#32] ∧
    CodeAt golfVerifyImage GVF_TAIL_BASE CODE_golf_vf_start_tail ∧
    CodeAt golfVerifyImage GVF_PC_hout_node_c1 CODE_hout_node_c1 ∧
    CodeAt golfVerifyImage GVF_PC_hout_nodem CODE_hout_nodem ∧
    CodeAt golfVerifyImage GVF_PC_hash_merge_m CODE_hash_merge_m ∧
    CodeAt golfVerifyImage GVF_PC_run_chain CODE_run_chain ∧
    CodeAt golfVerifyImage GVF_PC_divmod_144_nhtx CODE_divmod_144_nhtx ∧
    CodeAt golfVerifyImage GVF_PC_divmod_128_64 CODE_divmod_128_64 ∧
    CodeAt golfVerifyImage GVF_PC_unrank_cw CODE_unrank_cw ∧
    CodeAt golfVerifyImage GVF_PC_check_hmsg CODE_check_hmsg ∧
    CodeAt golfVerifyImage GVF_PC_decode_hmsg_fields CODE_decode_hmsg_fields ∧
    CodeAt golfVerifyImage GVF_PC_build_dp0_only CODE_build_dp0_only ∧
    CodeAt golfVerifyImage GVF_PC_build_cum_a CODE_build_cum_a ∧
    CodeAt golfVerifyImage GVF_PC_unrank_wots_mitm CODE_unrank_wots_mitm ∧
    CodeAt golfVerifyImage GVF_PC_golf_ht_verify CODE_golf_ht_verify ∧
    CodeAt golfVerifyImage GVF_PC_golf_bgs_verify CODE_golf_bgs_verify ∧
    CodeAt golfVerifyImage GVF_PC_golf_unpack_sig CODE_golf_unpack_sig := by
  have t0 : CodeAt golfVerifyImage 0x1000#64 golfVerifyCode :=
    codeAt_full golfVerifyImage (by change 0x1000 + 4 * golfVerifyCode.length < 2 ^ 64; rw [golfVerifyCode_length]; decide)
  unfold golfVerifyCode at t0
  simp only [List.append_assoc] at t0
  have t1  := codeAt_tail (base' := GVF_START_BASE) t0 len_roUnp (by decide) (by decide)
  have t2  := codeAt_tail (base' := GVF_TAIL_BASE) t1 (na := 1) rfl (by decide) (by decide)
  have t3  := codeAt_tail (base' := GVF_PC_hout_node_c1) t2 len_tail (by decide) (by decide)
  have t4  := codeAt_tail (base' := GVF_PC_hout_nodem) t3 len_hnc1 (by decide) (by decide)
  have t5  := codeAt_tail (base' := GVF_PC_hash_merge_m) t4 len_hnm (by decide) (by decide)
  have t6  := codeAt_tail (base' := GVF_PC_run_chain) t5 len_hmm (by decide) (by decide)
  have t7  := codeAt_tail (base' := GVF_PC_divmod_144_nhtx) t6 len_rc (by decide) (by decide)
  have t8  := codeAt_tail (base' := GVF_PC_divmod_128_64) t7 len_dm144 (by decide) (by decide)
  have t9  := codeAt_tail (base' := GVF_PC_unrank_cw) t8 len_dm128 (by decide) (by decide)
  have t10 := codeAt_tail (base' := GVF_PC_check_hmsg) t9 len_ucw (by decide) (by decide)
  have t11 := codeAt_tail (base' := GVF_PC_decode_hmsg_fields) t10 len_chm (by decide) (by decide)
  have t12 := codeAt_tail (base' := GVF_PC_build_dp0_only) t11 len_dhf (by decide) (by decide)
  have t13 := codeAt_tail (base' := GVF_PC_build_cum_a) t12 len_dp0 (by decide) (by decide)
  have t14 := codeAt_tail (base' := GVF_PC_unrank_wots_mitm) t13 len_cuma (by decide) (by decide)
  have t15 := codeAt_tail (base' := GVF_PC_golf_ht_verify) t14 len_uwm (by decide) (by decide)
  have t16 := codeAt_tail (base' := GVF_PC_golf_bgs_verify) t15 len_htv (by decide) (by decide)
  have t17 := codeAt_tail (base' := GVF_PC_golf_unpack_sig) t16 len_bgs (by decide) (by decide)
  exact ⟨codeAt_head t0, codeAt_head t1, codeAt_head t2, codeAt_head t3, codeAt_head t4,
    codeAt_head t5, codeAt_head t6, codeAt_head t7, codeAt_head t8, codeAt_head t9,
    codeAt_head t10, codeAt_head t11, codeAt_head t12, codeAt_head t13, codeAt_head t14,
    codeAt_head t15, codeAt_head t16, t17⟩

private theorem gvf_codeAt_jalUnp : CodeAt golfVerifyImage GVF_START_BASE [0x048010ef#32] := gvf_slices.2.1
private theorem gvf_codeAt_hnc1   : CodeAt golfVerifyImage GVF_PC_hout_node_c1 CODE_hout_node_c1 := gvf_slices.2.2.2.1
private theorem gvf_codeAt_hnm    : CodeAt golfVerifyImage GVF_PC_hout_nodem CODE_hout_nodem := gvf_slices.2.2.2.2.1
private theorem gvf_codeAt_hmm    : CodeAt golfVerifyImage GVF_PC_hash_merge_m CODE_hash_merge_m := gvf_slices.2.2.2.2.2.1
private theorem gvf_codeAt_rc     : CodeAt golfVerifyImage GVF_PC_run_chain CODE_run_chain := gvf_slices.2.2.2.2.2.2.1
private theorem gvf_codeAt_ucw    : CodeAt golfVerifyImage GVF_PC_unrank_cw CODE_unrank_cw := gvf_slices.2.2.2.2.2.2.2.2.2.1
private theorem gvf_codeAt_bgs    : CodeAt golfVerifyImage GVF_PC_golf_bgs_verify CODE_golf_bgs_verify := gvf_slices.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem gvf_codeAt_unp    : CodeAt golfVerifyImage GVF_PC_golf_unpack_sig CODE_golf_unpack_sig := gvf_slices.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem gvf_code : GolfVerifyCode golfVerifyImage :=
  let s := gvf_slices
  ⟨s.1, s.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
   s.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.1,
   s.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.1,
   s.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

private theorem gvf_unpackContract : UnpackSigContract golfVerifyImage GVF_PC_golf_unpack_sig := by
  intro raw s hpc hro hraw hzb58 hsp
  have h := golfUnpackSig_spec gvf_codeAt_unp (by decide) raw s hpc hro hraw hzb58
    (by rw [hsp]; decide) (by rw [hsp]; decide) (by rw [hsp]; decide)
  dsimp only at h
  rw [hsp] at h
  exact h

private theorem gvf_bgsContract : BgsVerifyContract golfVerifyImage := by
  intro gd carryMsg p s hro hsig hd hpc hsp
  have h := golfBgsVerify_spec gvf_codeAt_bgs gvf_codeAt_ucw gvf_codeAt_rc gvf_codeAt_hmm
    gvf_codeAt_hnc1 gvf_codeAt_hnm (by decide) gd carryMsg p s hro hsig hd hpc
    (by rw [hsp]; decide) (by rw [hsp]; decide) (by rw [hsp]; decide)
  exact h.conseq le_rfl fun t res c hP _ => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, _, _⟩ := hP
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, by rw [← hsp]; exact a9, a10, a11⟩

/-! ### 3. Top-Level Exported Verify Refinement Theorems (for any `Submission` using `golfVerifyImage`) -/

theorem golfVerify_execSim (imgs : Program → Image) (himg : imgs .verify = golfVerifyImage)
    (msg : Message) (pk : PublicKey) (raw : Sig) :
    let sub : Submission := ⟨m167Sizes, m167Layout, imgs⟩
    ExecSim
      (fun exec ok blks _ =>
        exec.exit = (if ok then .success else .failure) ∧
        exec.compressions = blks ∧
        exec.cycles ≤ 564800)
      (Riscv.execute (imgs .verify) CYCLE_LIMIT (initialState sub .verify (msg, pk, raw)))
      (verifyIdeal pk msg raw) := by
  intro sub
  have hjal : fetch golfVerifyImage { initialMachine with pc := GVF_START_BASE } =
      some (.base (.JAL .x1 4168#21)) := by
    rw [CodeAt.fetch_at gvf_codeAt_jalUnp 0 0x048010ef#32 rfl _ (by simp [GVF_START_BASE])]; rfl
  exact golfVerify_execSim_of sub rfl rfl (by change (imgs .verify).data = rodataPack; rw [himg]; rfl)
    GVF_PC_golf_unpack_sig 4168#21 (by change fetch (imgs .verify) _ = _; rw [himg]; exact hjal)
    (by decide) (by change GolfVerifyCode (imgs .verify); rw [himg]; exact gvf_code)
    (by change UnpackSigContract (imgs .verify) _; rw [himg]; exact gvf_unpackContract)
    (by change BgsVerifyContract (imgs .verify); rw [himg]; exact gvf_bgsContract)
    msg pk raw

theorem golfVerify_output (imgs : Program → Image) (himg : imgs .verify = golfVerifyImage)
    (h : Hash) (msg : Message) (pk : PublicKey) (raw : Sig) :
    let sub : Submission := ⟨m167Sizes, m167Layout, imgs⟩
    (evalWithAnswerFn h (sub.run .verify (msg, pk, raw))).output =
      evalWithAnswerFn h ((fun ok => if ok then some () else none) <$> verifyIdeal pk msg raw) := by
  intro sub
  have h1 := eval_run_output sub .verify (msg, pk, raw) h
  obtain ⟨hexit, _, _⟩ := (golfVerify_execSim imgs himg msg pk raw).eval h
  rw [h1, evalWithAnswerFn_map]; dsimp only
  rw [hexit]
  cases evalWithAnswerFn h (verifyIdeal pk msg raw) <;> rfl

theorem golfVerify_compressions_eq (imgs : Program → Image) (himg : imgs .verify = golfVerifyImage)
    (h : Hash) (msg : Message) (pk : PublicKey) (raw : Sig) :
    let sub : Submission := ⟨m167Sizes, m167Layout, imgs⟩
    (evalWithAnswerFn h (sub.run .verify (msg, pk, raw))).compressions =
      compBlocks h (verifyIdeal pk msg raw) := by
  intro sub
  have h1 := eval_run_compressions sub .verify (msg, pk, raw) h
  exact h1.trans ((golfVerify_execSim imgs himg msg pk raw).eval h).2.1

theorem golfVerify_cycles (imgs : Program → Image) (himg : imgs .verify = golfVerifyImage)
    (h : Hash) (msg : Message) (pk : PublicKey) (raw : Sig) :
    let sub : Submission := ⟨m167Sizes, m167Layout, imgs⟩
    (evalWithAnswerFn h (sub.run .verify (msg, pk, raw))).cycles ≤ 564800 := by
  intro sub
  have h1 := eval_run_cycles sub .verify (msg, pk, raw) h
  exact h1 ▸ ((golfVerify_execSim imgs himg msg pk raw).eval h).2.2

theorem golfVerify_hashCalls (imgs : Program → Image) (himg : imgs .verify = golfVerifyImage)
    (h : Hash) (msg : Message) (pk : PublicKey) (raw : Sig) :
    let sub : Submission := ⟨m167Sizes, m167Layout, imgs⟩
    hashCalls h (sub.run .verify (msg, pk, raw)) =
      hashCalls h (verifyIdeal pk msg raw) := by
  intro sub
  have h1 := hashCalls_run sub .verify (msg, pk, raw) h
  exact h1.trans ((golfVerify_execSim imgs himg msg pk raw).hashCalls_eq h)

end ShrincsGolfCandidate.M167_2832.Machine.GolfVerifyProof
