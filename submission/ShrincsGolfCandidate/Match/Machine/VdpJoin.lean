-- Modified 2026-12-19 (Yukon, verify L): the ranks start at 0x2fe4 (the start-up code moved 88 words up).
-- Modified 2026-12-19 (Yukon, verify V2): the tables take 67,669 steps from 0x21fc.
-- Modified 2026-12-19 (Yukon, verify V1): the tables take 67,666 steps (was 77,425); `Stale` for the 43/9 and 54/10 passes follows from the rows the earlier pass left (`stale_of`), for the first pass from the empty scratch rows.
-- Modified 2026-12-18 (Yukon, verify psplit): the table schedule moved down by 6 words.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): the verifier tables take 77,425 steps (was 80,065; 24 row calls, 110 fewer each).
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

theorem tables_run {im : Image} {s : MachineState} (h : Schedule im) (hp : s.pc = 0x21fc)
    (ha : s.getReg .x11 = W (scratch 0)) (hd : s.getReg .x9 = W 0xff4a40)
    (z : ∀ w p, CellRow s w p 0) (pad : Pad s)
    (empty : ∀ j, 0 < j → j ≤ 11 → ∀ i < 444, s.getMem (W (scratch j + 8*i)) = 0#64) :
    ∃ t, Steps im s 67669 67669 t ∧ t.pc = 0x2fe4 ∧
      DataAt tables 0xff4a40 t ∧ Work 0xff4a40 0xffcf70 s t := by
  obtain ⟨u,su,up,u9,uz,ur,ul,ud,um⟩ := plain_run h hp ha hd (z 43 11) pad
    (fun j h1 h2 i _ hi => empty j h1 h2 i hi)
  obtain ⟨v,uv,vp,v9,vz,vl,v10,v11,vd,vm⟩ := middle_run h up u9 ur uz (fun j hj => ul j (by omega))
    (fun j h1 h2 => by
      rcases (show j = 10 ∨ j = 11 by omega) with rfl | rfl
      · exact stale_of (ul 10 (by decide)) (by decide) (by decide)
      · exact stale_of (ul 11 (by decide)) (by decide) (by decide))
  have x := um.link vm (by decide) (by decide)
  have fresh : ∀ j, 0 < j → j ≤ 11 → Stale 54 10 j v := by
    intro j h1 h2
    rcases (show j ≤ 9 ∨ j = 10 ∨ j = 11 by omega) with c | rfl | rfl
    · exact stale_of (vl j c) (by decide) (by interval_cases j <;> decide)
    · exact stale_of v10 (by decide) (by decide)
    · exact stale_of v11 (by decide) (by decide)
  obtain ⟨t,vt,tp,_,td,tm⟩ := broad_run h vp v9 (x.base (z 54 10) (by decide)) vz fresh
  have y := vm.link tm (by decide) (by decide)
  have dl := y.keep ud (by decide) (by rw [plain_bytes]) (by decide)
  have dm := tm.keep vd (by decide) (by rw [middle_bytes]) (by decide)
  have both := joinData dl dm (by rw [plain_bytes]) (by rw [plain_bytes])
  refine ⟨t,(su.trans uv).trans vt,tp,?_,x.link tm (by decide) (by decide)⟩
  exact joinData both td (by rw [List.length_append,plain_bytes,DpBoot.middle_bytes])
    (by rw [List.length_append,plain_bytes,DpBoot.middle_bytes])


end ShrincsGolfCandidate.S2769.Machine.Vdp
