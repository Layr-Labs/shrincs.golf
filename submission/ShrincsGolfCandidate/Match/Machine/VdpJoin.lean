-- Modified 2026-12-17 (Yukon, link V2): one shared verifier path route with a three-parameter decoder (path code 204 -> 142 words; helpers, fold and boot down 0xf8), after ty-perbole's PR 1006 (submission d31e404c); base Yukon link V1 on U3 on Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link V1): verifier fold rolled into counted pair/mask loops (829 -> 214 words), after ty-perbole's PR 1006 (submission d31e404c); base Yukon link U3 on Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link U2 = our T1): verifier row-call block as counted loops; base Yukon link U1 on Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, pad chain on PR 993): the verifier code behind the path core moved down by 50 words; addresses and jump words follow.
-- Modified 2026-12-17 (Yukon, path links on PR 993): the verifier code behind the path routes moved down by 164 words; addresses and jump words follow.
-- PiHiker 2026-12-16. Share verifier chain setup just before the two walk loops.
-- Modified 2026-12-16 by PiHiker. Batch row copies in groups of four.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Share the verifier's two WOTS loop bodies with an x1 return link.
-- Modified 2026-12-16 by PiHiker. Reestablish the logical verifier table image after synthesis.
import ShrincsGolfCandidate.Match.Machine.VdpTables

namespace ShrincsGolfCandidate.S2769.Machine.Vdp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (saved ScanRegs Apart read_away Pad CellRow scratch window runVal pad_write
  segment emit_segment spanBounds segment_length last)

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

open DpBoot (tables plain_bytes)

theorem middle_bytes : middle.length = 4872 := DpBoot.middle_bytes

theorem tables_run {im : Image} {s : MachineState} (h : Schedule im) (hp : s.pc = 0x30fc)
    (ha : s.getReg .x11 = W (scratch 0)) (hd : s.getReg .x9 = W 0xff4a40)
    (z : ∀ w p, CellRow s w p 0) (pad : Pad s) :
    ∃ t, Steps im s 80065 80065 t ∧ t.pc = 0x319c ∧
      DataAt tables 0xff4a40 t ∧ Work 0xff4a40 0xffcf70 s t := by
  obtain ⟨u,su,up,u9,uz,ur,ud,um⟩ := plain_run h hp ha hd (z 43 11) pad
  obtain ⟨v,uv,vp,v9,vz,vd,vm⟩ := middle_run h up u9 ur uz
  have x := um.link vm (by decide) (by decide)
  obtain ⟨t,vt,tp,_,td,tm⟩ := broad_run h vp v9 (x.base (z 54 10) (by decide)) vz
  have y := vm.link tm (by decide) (by decide)
  have dl := y.keep ud (by decide) (by rw [plain_bytes]) (by decide)
  have dm := tm.keep vd (by decide) (by rw [middle_bytes]) (by decide)
  have both := joinData dl dm (by rw [plain_bytes]) (by rw [plain_bytes])
  refine ⟨t,(su.trans uv).trans vt,tp,?_,x.link tm (by decide) (by decide)⟩
  exact joinData both td (by rw [List.length_append,plain_bytes,DpBoot.middle_bytes])
    (by rw [List.length_append,plain_bytes,DpBoot.middle_bytes])


end ShrincsGolfCandidate.S2769.Machine.Vdp
