-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.MoreReads

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 40000

specialize_rom "A156.VerifyWalk.Owner.load_first A156.VerifyWalk.Owner.read2658 A156.VerifyWalk.Owner.load_width A156.VerifyWalk.Owner.read2640 A156.VerifyWalk.Owner.width_step"
specialize_rom "A156.VerifyWalk.Owner.high_branch A156.VerifyWalk.Owner.load_more A156.VerifyWalk.Owner.read2664 A156.VerifyWalk.Owner.Live.read_high A156.VerifyWalk.Owner.read261c"
specialize_rom "A156.VerifyWalk.Owner.low_branch A156.VerifyWalk.Owner.read2628 A156.VerifyWalk.Owner.Live.read_low A156.VerifyWalk.Owner.read2688 A156.VerifyWalk.Owner.join_path"
specialize_rom "A156.VerifyWalk.Owner.Live.unpack A156.VerifyWalk.Owner.Live.one A156.VerifyWalk.Owner.Live.climbed A156.VerifyWalk.Owner.read24b4 A156.VerifyWalk.Owner.read24c0"
specialize_rom "A156.VerifyWalk.Owner.Live.last_high A156.VerifyWalk.Owner.read2464 A156.VerifyWalk.Owner.final_width A156.VerifyWalk.Owner.read2480 A156.VerifyWalk.Owner.read2490"
specialize_rom "A156.VerifyWalk.Owner.Live.last_low A156.VerifyWalk.Owner.read24f0 A156.VerifyWalk.Owner.tip_path A156.VerifyWalk.Owner.Live.final_pair A156.VerifyWalk.Terminal.Backing"
specialize_rom "A156.VerifyWalk.Terminal.Backing.live A156.VerifyWalk.Terminal.Backing.saved A156.VerifyWalk.Owner.nonce_path A156.VerifyWalk.Owner.callO A156.VerifyWalk.Terminal.static_magic"
specialize_rom "A156.VerifyWalk.Owner.cellsO A156.VerifyWalk.Terminal.Backing.rows A156.VerifyWalk.Owner.lg_signed A156.VerifyWalk.Owner.start_frame A156.VerifyWalk.Owner.start_path"
specialize_rom "A156.VerifyWalk.Owner.Live.opening_walk A156.VerifyWalk.Owner.entire A156.VerifyWalk.Owner.frame A156.VerifyWalk.Terminal.Backing.digits A156.VerifyWalk.Terminal.Backing.kept"
specialize_rom "A156.VerifyWalk.Terminal.Backing.sites A156.VerifyWalk.Terminal.Backing.transport A156.VerifyWalk.Ring.Safe.transfer A156.VerifyWalk.Owner.globals A156.VerifyWalk.Owner.whole"
specialize_rom "A156.VerifyWalk.Ring.chain_row A156.VerifyWalk.Sub.wire_cell A156.VerifyWalk.Sub.whole A156.VerifyWalk.Sub.saved_leaf A156.VerifyWalk.Sub.start"
specialize_rom "A156.VerifyWalk.Ring.read_rows A156.VerifyWalk.Ring.wire_cell A156.VerifyWalk.Ring.whole A156.VerifyWalk.Paths.Front A156.VerifyWalk.Paths.Front.rows"
specialize_rom "A156.VerifyWalk.Paths.Front.kept A156.VerifyWalk.Paths.Front.live A156.VerifyWalk.Paths.Front.saved A156.VerifyWalk.Terminal.Ranked.backing A156.VerifyWalk.Terminal.Ranked.as_source"
specialize_rom "A156.VerifyWalk.Terminal.after_rank"
