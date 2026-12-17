-- Modified 2026-12-17 (Yukon, link R4 = our P7 ported): packer emit64 helper moved into the dead hole at 0x2440; base Yukon link R3 on PiHiker PR 993 (d06764f3), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link R3 = our P6 ported): packer muladd helper moved into the route-code nop hole at 0x651c, idea from zereraz submission 8ff7dc82; base Yukon link R2 on PiHiker PR 993 (d06764f3), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link R2 = our P5 ported): two sign boot routines moved into unreachable holes; base Yukon link R1 on PiHiker PR 993 (d06764f3), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link R1 = our P1 ported): never-executed sign nops filled with relocated code; base PiHiker PR 993 (d06764f3), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- PiHiker, 2026-12-16. Share the signer conversion loop and fit two startup routines in the released slots.
-- PiHiker, 2026-12-16. Pack the route operands into a single LUI and share the decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
import ShrincsGolfCandidate.Match.Machine.DpGroups

/-! # The width 43 table, its two private rows, and the width 54 table -/

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000


variable {im : Image} {s : MachineState}

def middle : List Byte := (dpBytes 43 2 11).drop 7640

theorem tail_start : middle = chunks 43 9 9 2 := by
  have d : dpBytes 43 2 11 = dpPack 43 9 (widths 43 9 (9+2)) := rfl
  have l : (dpPack 43 9 (widths 43 9 9)).length = 7640 := by
    rw [dpPack_length,widths_length]
    rfl
  rw [middle,d,chunks_pack,← l,List.drop_left]

theorem plain_run (h : Schedule im) (hp : s.pc = 0x7cdc)
    (ha : s.getReg .x11 = W (scratch 0)) (hd : s.getReg .x9 = W 0xff4a40)
    (z : CellRow s 43 11 0) (pad : Pad s) :
    ∃ t, Steps im s 64721 64721 t ∧ t.pc = 0x7d68 ∧ t.getReg .x9 = W 0xff7b28 ∧ Pad t ∧
      CellRow t 43 9 9 ∧ DataAt (dpBytes 43 0 11) 0xff4a40 t ∧ Work 0xff4a40 0xff7b28 s t := by
  have su := symRun_sound seedABlock h.seedA s hp trivial
  obtain ⟨t,ut,tp,t9,tz,tr,td,tm⟩ := table_rows (s:=seedABlock.res.toState s)
    h.engine h.plain plain_calls rfl (by rw [show (seedABlock.res.toState s).getReg .x1 = 0x7ce4#64 from rfl];rfl) ha hd rfl z pad (by decide) (by decide) (by decide)
    (by decide) (by decide) plain_length
  rw [plain_cycles] at ut
  exact ⟨t,su.trans ut,tp,t9,tz,tr,td,tm⟩

theorem middle_run (h : Schedule im) (hp : s.pc = 0x7d68)
    (hd : s.getReg .x9 = W 0xff7b28) (z : CellRow s 43 9 9) (pad : Pad s) :
    ∃ t, Steps im s 15012 15012 t ∧ t.pc = 0x7d88 ∧ t.getReg .x9 = W 0xff8e30 ∧ Pad t ∧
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

theorem broad_run (h : Schedule im) (hp : s.pc = 0x7d88) (hd : s.getReg .x9 = W 0xff8e30)
    (z : CellRow s 54 10 0) (pad : Pad s) :
    ∃ t, Steps im s 69953 69953 t ∧ t.pc = 0x7e1c ∧ t.getReg .x9 = W 0xffcf70 ∧
      DataAt (dpBytes 54 1 11) 0xff8e30 t ∧ Work 0xff8e30 0xffcf70 s t := by
  have sb := symRun_sound resumeCBlock h.resumeC s hp trivial
  let b := resumeCBlock.res.toState s
  have bu := symRun_sound seedCBlock h.seedC b rfl trivial
  obtain ⟨t,ut,tp,t9,_,_,td,tm⟩ := table_rows (s:=seedCBlock.res.toState b)
    h.engine h.broad broad_calls rfl (by rw [show (seedCBlock.res.toState b).getReg .x1 = 0x7d98#64 from rfl];rfl) rfl hd rfl z pad (by decide) (by decide) (by decide)
    (by decide) (by decide) broad_length
  rw [broad_cycles] at ut
  exact ⟨t,(sb.trans bu).trans ut,tp,t9,td,tm⟩

end ShrincsGolfCandidate.S2769.Machine.DpBoot
