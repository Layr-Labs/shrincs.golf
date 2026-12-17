-- Modified 2026-12-17 (Yukon, link U3): sign boot row/emit routine (15 words) moved into never-executed sign padding at 0x2414; base Yukon link U2 on Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, signer tail as a third unpack pass): the stored segment is 3,069 bytes at 0xfff400; the first two passes leave the table words and `LzSg.top` (masks, packet and the third stream) at 0xfff7b0.
-- Modified 2026-12-17 (Yukon, rank tables generated at start-up on PR 993): the stored segment is 3,024 bytes at 0xfff430 and the second pass leaves the 1,248-byte rank part of the PR 996 generator at 0xfffb20.
-- Modified 2026-12-17 (Yukon, two unpack passes on PR 993): the one-pass tape start-up is replaced by the two unpack passes of LzSg (the loop stays in the slot at 0x17a4); `activate` runs both and leaves the table words at 0xff2970 and the rank stream at 0xfff520.
-- Modified 2026-12-17 (Yukon, quad routine for the digits 7..10): the signer packer is 12 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, quad routine shared with the chain loop): the signer packer is 22 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, packed path quads): the signer packer is 84 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, helper moves on PR 993): muladd and emit_var leave the packer for the never-executed padding at 0x651c and 0x1e94, as in PR 989; the packer is 25 words shorter.
-- Modified 2026-12-17 (Yukon, hole fill on PR 993): carry, reread and fOpen move into never-executed padding (0x61d4, 0x6694, 0x1c48) as in the hole-fill layout of PR 989; the signer tail is 96 words shorter.
-- Modified 2026-12-17 (Yukon, chunk join): the signer header is 80 words shorter; the packer address, lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, shared route tails): the signer packer is 96 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- PiHiker, 2026-12-16. Share the signer conversion loop and fit two startup routines in the released slots.
-- PiHiker, 2026-12-16. Expand the signer prefix in place before the existing data loader.
import ShrincsGolfCandidate.Match.Machine.DpInstall
import ShrincsGolfCandidate.Match.Machine.LzSgTab

/-! # Unpack the signer data in two passes before the existing data loader

The stored segment (`LzSg.data`, 3,069 bytes at `0xfff400`) is unpacked by the first two passes
of `LzSg`: the 1050 table words to `0xff2970` and the masks and the generator packet to `0xfffb20`
(inside `LzSg.top` at `0xfff7b0`, where the third stream also waits).  The loop stays in
the 32-word slot at `0x17a4`; the generator then continues at `0x7848`. -/

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp

set_option maxRecDepth 12000

theorem activate {im : Image} {s : MachineState}
    (hs : CodeAt im 0x783c LzSg.startCode) (hh : CodeAt im 0x156c LzSg.headPad)
    (hc : CodeAt im 0x17a4 LzSg.slotCode) (hp : s.pc = 0x783c)
    (hr : s.getReg .x2 = W 0xfff400) (empty : Blank s) (ld : DataAt LzSg.data 0xfff400 s)
    (hz : ∀ a : Word, 0xff2970 ≤ a.toNat → (a.toNat < 0xfff400 ∨ 0xfffffd ≤ a.toNat) →
      s.getMem a = 0#64) :
    ∃ t j, Steps im s j j t ∧ j ≤ LzSg.stageSteps ∧ t.pc = 0x7848 ∧ Blank t ∧
      DataAt SigWindow.dst 0xff2970 t ∧ DataAt LzSg.top 0xfff7b0 t ∧
      MemEqOutside [(0xfe05f0,0x1000000)] s t := by
  obtain ⟨t,j,hj,st,tp,td,tc,tm⟩ :=
    LzSg.run hs hh hc SigWindow.dst_len dst_match s hp hr ld hz
  have tm' (q : Word) (hq : q.toNat < 0xff2970 ∨ 0x1000000 ≤ q.toNat) :
      t.getMem q = s.getMem q :=
    tm q (by simp;omega)
  refine ⟨t,j,st,hj,tp,?_,td,tc,?_⟩
  · intro q lq uq
    exact (tm' (W q) (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)];omega))).trans (empty q lq uq)
  · intro q hq
    exact tm' q (by simp at hq;omega)

end ShrincsGolfCandidate.S2769.Machine.DpBoot
