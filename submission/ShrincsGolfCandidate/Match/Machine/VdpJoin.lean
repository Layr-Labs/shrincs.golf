-- Modified 2026-12-22 (Yukon, P6e / Cut 1: join A/B/C paired-row passes; idea: public notes 43b83921, 14bfdedf)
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

theorem tables_run {im : Image} {s : MachineState} (h : Schedule im) (hp : s.pc = 0x2b28)
    (ha : s.getReg .x11 = W (scratch 0)) (hd : s.getReg .x9 = W 0xff4a40) (h7 : s.getReg .x7 = 1#64)
    (z : ∀ w p, CellRow s w p 0) (pad : Pad s) (zall : ∀ m, 1 ≤ m → m ≤ 11 → Zero s m 0) :
    ∃ t, Steps im s 62398 62398 t ∧ t.pc = 0x2bc0 ∧
      DataAt tables 0xff4a40 t ∧ Work 0xff4a40 0xffcf70 s t := by
  obtain ⟨u, su, up, u9, u7, u21, uz, ur, ud, um⟩ := plain_run h hp ha hd h7 (z 43 11) pad zall
  obtain ⟨v, uv, vp, v9, v7, v21, vz, vd, vm, va⟩ := middle_run h up u9 ur uz
  have x : Work 0xff4a40 0xffcf70 s v := fun q hq => by
    simp only [List.forall_mem_cons] at hq
    exact (vm q (by simp only [List.forall_mem_cons]; exact ⟨hq.1, hq.2.1.imp_left (by omega), by simp⟩)).trans
      (um q (by simp only [List.forall_mem_cons]; exact ⟨hq.1, hq.2.1, by simp⟩))
  have zc : ∀ j < 11, Zero v (j + 1) (2 * r2Pairs 54 10 j) := by
    intro j hj
    by_cases a : j < 9
    · exact zero_of_row (va (j + 1) (by omega)) (by decide) (by interval_cases j <;> decide)
    · exact zero_top (by interval_cases j <;> decide)
  obtain ⟨t, vt, tp, _, td, tm⟩ := broad_run h vp v9
    (v7.trans u7) (v21.trans u21) (x.base (z 54 10) (by decide)) vz zc
  have dl := tm.keep (vm.keep ud (by decide) (by rw [plain_bytes]) (by decide))
    (by decide) (by rw [plain_bytes]; decide) (by decide)
  have dm := tm.keep vd (by decide) (by rw [middle_bytes]) (by decide)
  have both := joinData dl dm (by rw [plain_bytes]) (by rw [plain_bytes])
  have w_all : Work 0xff4a40 0xffcf70 s t := fun q hq => by
    simp only [List.forall_mem_cons] at hq
    exact (tm q (by simp only [List.forall_mem_cons]; exact ⟨hq.1, hq.2.1.imp_left (by omega), by simp⟩)).trans
      (x q (by simp only [List.forall_mem_cons]; exact ⟨hq.1, hq.2.1, by simp⟩))
  refine ⟨t, (su.trans uv).trans vt, tp, ?_, w_all⟩
  exact joinData both td (by rw [List.length_append, plain_bytes, DpBoot.middle_bytes])
    (by rw [List.length_append, plain_bytes, DpBoot.middle_bytes])

end ShrincsGolfCandidate.S2769.Machine.Vdp
