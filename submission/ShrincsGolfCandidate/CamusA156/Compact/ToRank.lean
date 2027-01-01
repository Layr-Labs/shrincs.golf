-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.RankProof

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 40000

specialize_rom "A156.VerifyWalk.Paths.Front.words A156.VerifyWalk.Paths.Front.keep A156.VerifyWalk.TopFrame A156.VerifyWalk.TopFrame.a1 A156.VerifyWalk.TopFrame.a4"
specialize_rom "A156.VerifyWalk.TopFrame.a5 A156.VerifyWalk.TopFrame.live A156.VerifyWalk.TopFrame.pc A156.VerifyWalk.TopFrame.sp A156.VerifyWalk.TopFrame.words"
specialize_rom "A156.VerifyWalk.Paths.owner_path A156.VerifyWalk.TopFrame.pair A156.VerifyWalk.TopFrame.ptr A156.VerifyWalk.Paths.owner_saved A156.VerifyWalk.TopFrame.kept"
specialize_rom "A156.VerifyWalk.Paths.ring_entry A156.VerifyWalk.Paths.start_ring A156.VerifyWalk.Paths.through_ring"
