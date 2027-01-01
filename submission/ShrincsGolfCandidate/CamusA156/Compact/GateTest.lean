-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.ToRank

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 40000

specialize_rom "A156.VerifyWalk.data_keep A156.VerifyWalk.factors_of_data A156.VerifyWalk.join_on_cut A156.VerifyWalk.gates A156.VerifyWalk.gate_check"
