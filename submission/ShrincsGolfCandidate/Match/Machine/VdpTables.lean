-- Modified 2026-12-16 (Yukon, digit calls): the verifier code behind the suffix groups moved down by 122 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, scan loop): the verifier code behind the long-division scan moved down by 210 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, limb loop): the verifier code behind the suffix limb copy moved down by 250 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, group loop): the verifier code behind the suffix groups moved down by 580 words; addresses and jump words follow.
-- Modified 2026-12-16 by PiHiker. Batch row copies in groups of four.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Share the verifier's two WOTS loop bodies with an x1 return link.
-- Modified 2026-12-16 by PiHiker. Build the three verifier row groups.
import ShrincsGolfCandidate.Match.Machine.VdpGroups

namespace ShrincsGolfCandidate.S2769.Machine.Vdp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (saved ScanRegs Apart read_away Pad CellRow scratch window runVal pad_write
  segment emit_segment spanBounds segment_length last)

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000



variable {im : Image} {s : MachineState}

def middle : List Byte := (dpBytes 43 2 11).drop 7640

theorem tail_start : middle = chunks 43 9 9 2 := by
  have d : dpBytes 43 2 11 = dpPack 43 9 (widths 43 9 (9+2)) := rfl
  have l : (dpPack 43 9 (widths 43 9 9)).length = 7640 := by
    rw [dpPack_length,widths_length]
    rfl
  rw [middle,d,chunks_pack,← l,List.drop_left]

theorem plain_run (h : Schedule im) (hp : s.pc = 0x4300)
    (ha : s.getReg .x11 = W (scratch 0)) (hd : s.getReg .x9 = W 0xff4a40)
    (z : CellRow s 43 11 0) (pad : Pad s) :
    ∃ t, Steps im s 35502 35502 t ∧ t.pc = 0x438c ∧ t.getReg .x9 = W 0xff7b28 ∧ Pad t ∧
      CellRow t 43 9 9 ∧ DataAt (dpBytes 43 0 11) 0xff4a40 t ∧ Work 0xff4a40 0xff7b28 s t := by
  have su := symRun_sound seedABlock h.seedA s hp trivial
  obtain ⟨t,ut,tp,t9,tz,tr,td,tm⟩ := table_rows (s:=seedABlock.res.toState s)
    h.engine h.plain plain_calls rfl (by rw [show (seedABlock.res.toState s).getReg .x1 = 0x4308#64 from rfl];rfl) ha hd rfl z pad (by decide) (by decide) (by decide)
    (by decide) (by decide) plain_length
  rw [plain_cycles] at ut
  exact ⟨t,su.trans ut,tp,t9,tz,tr,td,tm⟩

theorem middle_run (h : Schedule im) (hp : s.pc = 0x438c)
    (hd : s.getReg .x9 = W 0xff7b28) (z : CellRow s 43 9 9) (pad : Pad s) :
    ∃ t, Steps im s 7428 7428 t ∧ t.pc = 0x43ac ∧ t.getReg .x9 = W 0xff8e30 ∧ Pad t ∧
      DataAt middle 0xff7b28 t ∧ Work 0xff7b28 0xff8e30 s t := by
  have su := symRun_sound resumeBBlock h.resumeB s hp trivial
  obtain ⟨t,ut,tp,_,t9,_,tz,td,tm⟩ := rows (s:=resumeBBlock.res.toState s)
    h.engine h.tailB 2 tailB_calls rfl rfl hd z pad (by decide) (by decide)
    (by decide) (by decide) (by decide) (by rw [tailB_length];decide)
  rw [tailB_cycles] at ut
  rw [tailB_length] at t9 tm
  rw [tail_start]
  refine ⟨t,su.trans ut,tp,t9,tz,td,?_⟩
  intro x hx
  apply tm
  simp [scratch] at hx ⊢
  omega

theorem broad_run (h : Schedule im) (hp : s.pc = 0x43ac) (hd : s.getReg .x9 = W 0xff8e30)
    (z : CellRow s 54 10 0) (pad : Pad s) :
    ∃ t, Steps im s 37082 37082 t ∧ t.pc = 0x4440 ∧ t.getReg .x9 = W 0xffcf70 ∧
      DataAt (dpBytes 54 1 11) 0xff8e30 t ∧ Work 0xff8e30 0xffcf70 s t := by
  have sb := symRun_sound resumeCBlock h.resumeC s hp trivial
  let b := resumeCBlock.res.toState s
  have bu := symRun_sound seedCBlock h.seedC b rfl trivial
  obtain ⟨t,ut,tp,t9,_,_,td,tm⟩ := table_rows (s:=seedCBlock.res.toState b)
    h.engine h.broad broad_calls rfl (by rw [show (seedCBlock.res.toState b).getReg .x1 = 0x43bc#64 from rfl];rfl) rfl hd rfl z pad (by decide) (by decide) (by decide)
    (by decide) (by decide) broad_length
  rw [broad_cycles] at ut
  exact ⟨t,(sb.trans bu).trans ut,tp,t9,td,tm⟩


end ShrincsGolfCandidate.S2769.Machine.Vdp
