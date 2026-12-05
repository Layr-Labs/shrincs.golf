import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.CarryMachine.Images

namespace ShrincsGolfCandidate.Bgs4.CarryMachine.CodeAt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4 Machine Machine.Rv Machine.Base
open CarryMachine.Images
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem codeAt_initTables_sign : CodeAt signImage AutoLayout.SG_PC_init_tables initTablesCode :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_initTables_verify : CodeAt verifyImage AutoLayout.VR_PC_init_tables initTablesCode :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_bgsBuildDp_sign : CodeAt signImage AutoLayout.SG_PC_bgs_build_dp bgsBuildDpCode :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_bgsBuildDp_verify : CodeAt verifyImage AutoLayout.VR_PC_bgs_build_dp bgsBuildDpCode :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_bgsUnrank_sign : CodeAt signImage AutoLayout.SG_PC_bgs_unrank bgsUnrankCode :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_bgsUnrank_verify : CodeAt verifyImage AutoLayout.VR_PC_bgs_unrank bgsUnrankCode :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_bgsCheckHMsg_sign : CodeAt signImage AutoLayout.SG_PC_bgs_check_hmsg bgsCheckHMsgCode :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_bgsCheckHMsg_verify : CodeAt verifyImage AutoLayout.VR_PC_bgs_check_hmsg bgsCheckHMsgCode :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_bgsExtractRanks_sign : CodeAt signImage AutoLayout.SG_PC_bgs_extract_ranks bgsExtractRanksCode :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_bgsExtractRanks_verify :
    CodeAt verifyImage AutoLayout.VR_PC_bgs_extract_ranks (bgsExtractRanksCodeFor 0x7e4002ef#32) :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_gammaSelect_sign : CodeAt signImage 0x2b54#64 (gammaSelectCode.drop 2) :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_gammaSelect_verify : CodeAt verifyImage 0x23bc#64 (gammaSelectCode.drop 2) :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_decodeWots_sign : CodeAt signImage AutoLayout.SG_PC_decode_wots decodeWotsCode :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_decodeWots_verify : CodeAt verifyImage AutoLayout.VR_PC_decode_wots decodeWotsCode :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_runChain_sign : CodeAt signImage AutoLayout.SG_PC_run_chain runChainCode :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_runChain_verify : CodeAt verifyImage AutoLayout.VR_PC_run_chain runChainCode :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_houtRed_sign : CodeAt signImage AutoLayout.SG_PC_hout_red houtRedCode :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_houtRed_verify : CodeAt verifyImage AutoLayout.VR_PC_hout_red houtRedCode :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_writeSigNode_sign : CodeAt signImage AutoLayout.SG_PC_write_sig_node writeSigNodeCode :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_writeSigNode_verify : CodeAt verifyImage AutoLayout.VR_PC_write_sig_node writeSigNodeCode :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_readSigNode_sign : CodeAt signImage AutoLayout.SG_PC_read_sig_node readSigNodeCode :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_readSigNode_verify : CodeAt verifyImage AutoLayout.VR_PC_read_sig_node readSigNodeCode :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_bgsEdgeGuard_sign : CodeAt signImage AutoLayout.SG_PC_bgs_edge_guard bgsEdgeGuardCode :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_mulAddLimbs_sign : CodeAt signImage AutoLayout.SG_PC_muladd_limbs mulAddLimbsCode :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_putBits_sign : CodeAt signImage AutoLayout.SG_PC_put_bits putBitsCode :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_packSig_sign : CodeAt signImage AutoLayout.SG_PC_pack_sig packSigCode :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_getBits_verify : CodeAt verifyImage AutoLayout.VR_PC_get_bits getBitsCode :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_divModLimbs_verify : CodeAt verifyImage AutoLayout.VR_PC_divmod_limbs divModLimbsCode :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_unpackSig_verify : CodeAt verifyImage AutoLayout.VR_PC_unpack_sig unpackSigCode :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_chainIdxBuild_sign : CodeAt signImage 0x2324#64 chainIdxBuildCode :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_chainIdxVer_verify : CodeAt verifyImage 0x1e94#64 chainIdxVerCode :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_addModR_sign : CodeAt signImage AutoLayout.SG_PC_sign_hmsg_next addModRCode :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

set_option maxRecDepth 16000 in
theorem codeAt_SG_stubs : CodeAt Images.signImage 0x2bac#64 Images.signStubs :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

set_option maxRecDepth 16000 in
theorem codeAt_VR_stubs : CodeAt Images.verifyImage 0x2414#64 Images.verifyStubs :=
  Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

end ShrincsGolfCandidate.Bgs4.CarryMachine.CodeAt
