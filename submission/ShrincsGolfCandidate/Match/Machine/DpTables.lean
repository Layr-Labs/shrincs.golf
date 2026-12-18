-- Modified 2026-12-17 (Yukon, X2: signer relink from 0x5114 on PR 1008): signer pcs at or after 0x5144 relinked; the 12 NOPs at 0x5114 and the 3 unused words at 0x52cc are dropped and the 15-word boot row/emit routine moves into the never-executed spare pickCode words at 0x2414 (as our link U3 on PR 1002).
-- Modified 2026-12-16. Share the leaf initializers and embed the signer startup inside the vacated space.
-- Modified 2026-12-16. Share header reconstruction across 41 scanner calls and relocate the signer packer and startup by 80 words.
-- Modified 2026-12-16. Adapt prasincs PR 992 P2/P4 counted signer rows to the two-pass startup from PR 991. Keep the scan and row helpers in the boot region.
-- Modified 2026-12-16 (Yukon, link P7): packer emit64 helper moved into the dead hole at 0x2440 (continues the hole fills of links P1/P5); base Yukon link P6 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P6): packer muladd helper moved into the route-code nop hole at 0x651c, idea from zereraz submission 8ff7dc82; base Yukon link P5 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P5): two sign boot routines moved into unreachable holes; base Yukon link P4 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P4): constant-step loop for the width-43 row table; base Yukon link P3 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P2): boot row calls of the signer tables run as two counted loops; base Yukon link P1 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16. Store three path parameters in one instruction and share their decoder.
-- Modified 2026-12-16 (Yukon, link P1): never-executed sign nops filled with relocated code; base PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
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

/-- Width 43 rows 0..10 after the seed: loop registers, ten looped rows, row 10. -/
theorem plain_body (h : Schedule im) {u : MachineState} (up : u.pc = 0x516c)
    (u11 : u.getReg .x11 = W (scratch 0)) (u9 : u.getReg .x9 = W (0xff4a40+8))
    (uc : CellRow u 43 11 0) (uz : Pad u) :
    ∃ t, Steps im u 64712 64712 t ∧ t.pc = 0x5190 ∧ RowGrp 43 11 0 11 (0xff4a40+8) u t := by
  have sv := symRun_sound setABlock h.setA u up trivial
  obtain ⟨hd0,hd1,hd2,hd3,hd4⟩ := loopA_head
  obtain ⟨t,vt,tp,t11,g1⟩ := loopK_all (s:=setABlock.res.toState u) h.engine h.loopA hd0 hd1 hd2
    hd3 hd4 (lo:=0) (d:=0xff4a40+8) (L:=232) 9 loopA_spans loopA_last rfl u11 u9
    rfl rfl uc uz (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [chunks_len_eq]; decide) (by decide)
  obtain ⟨x,tx,xp,g2⟩ := rows_grp (s:=t) h.engine h.lastA (lo:=10)
    (d:=0xff4a40+8+(chunks 43 11 0 (9+1)).length) 1 lastA_calls (by rw [tp]; rfl) t11 g1.1
    (g1.2.1 10 (by decide) (by decide)) g1.2.2.1 (by decide) (by decide) (by decide)
    (by rw [chunks_len_eq]; decide) (by rw [chunks_len_eq]; decide)
    (by rw [chunks_len_eq,chunks_len_eq]; decide)
  have all := join_groups g1 g2 (by decide) (by decide) (by rw [chunks_len_eq]; decide)
  have n2 : setABlock.res.steps = 2 := rfl
  have c2 : setABlock.res.cycles = 2 := rfl
  rw [n2,c2] at sv
  have xp' : x.pc = 0x5190 := by rw [xp]; decide
  have e11 : 9+1+1 = 11 := rfl
  rw [e11] at all
  have all' : RowGrp 43 11 0 11 (0xff4a40+8) u x := all
  exact ⟨x,Steps.of_eq ((sv.trans vt).trans tx) plain_cycles plain_cycles,xp',all'⟩

theorem plain_run (h : Schedule im) (hp : s.pc = 0x5164)
    (ha : s.getReg .x11 = W (scratch 0)) (hd : s.getReg .x9 = W 0xff4a40)
    (z : CellRow s 43 11 0) (pad : Pad s) :
    ∃ t, Steps im s 64733 64733 t ∧ t.pc = 0x5190 ∧ t.getReg .x9 = W 0xff7b28 ∧ Pad t ∧
      CellRow t 43 9 9 ∧ DataAt (dpBytes 43 0 11) 0xff4a40 t ∧ Work 0xff4a40 0xff7b28 s t := by
  have su := symRun_sound seedABlock h.seedA s hp trivial
  obtain ⟨t,ut,tp,t9,tz,tr,td,tm⟩ := table_body (s:=seedABlock.res.toState s) (G:=64712)
    h.engine rfl (by rw [show (seedABlock.res.toState s).getReg .x1 = 0x516c#64 from rfl];rfl) ha hd rfl z pad (by decide) (by decide) (by decide)
    (by decide) (by decide) plain_length (fun _ up u11 u9 uc uz => plain_body h up u11 u9 uc uz)
  exact ⟨t,su.trans ut,tp,t9,tz,tr,td,tm⟩

theorem middle_run (h : Schedule im) (hp : s.pc = 0x5190)
    (hd : s.getReg .x9 = W 0xff7b28) (z : CellRow s 43 9 9) (pad : Pad s) :
    ∃ t, Steps im s 15012 15012 t ∧ t.pc = 0x51b0 ∧ t.getReg .x9 = W 0xff8e30 ∧ Pad t ∧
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

/-- Width 54 rows 0..10 after the seed: loop registers, nine looped rows, rows 9 and 10. -/
theorem broad_body (h : Schedule im) {u : MachineState} (up : u.pc = 0x51c0)
    (u11 : u.getReg .x11 = W (scratch 0)) (u9 : u.getReg .x9 = W (0xff8e30+8))
    (uc : CellRow u 54 10 0) (uz : Pad u) :
    ∃ t, Steps im u 69952 69952 t ∧ t.pc = 0x51fc ∧ RowGrp 54 10 0 11 (0xff8e30+8) u t := by
  have sv := symRun_sound setCBlock h.setC u up trivial
  obtain ⟨hd0,hd1,hd2,hd3,hd4⟩ := loopC_head
  obtain ⟨t,vt,tp,t11,g1⟩ := loop_all (s:=setCBlock.res.toState u) h.engine h.loopC hd0 hd1 hd2
    hd3 hd4 (lo:=0) (d:=0xff8e30+8) (v:=27) (c:=53) (L:=266) 8 loopC_spans loopC_last rfl u11 u9
    rfl rfl rfl rfl uc uz (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [chunks_len_eq]; decide) (by decide) (by decide) (by decide)
  obtain ⟨x,tx,xp,g2⟩ := rows_grp (s:=t) h.engine h.lastC (lo:=9)
    (d:=0xff8e30+8+(chunks 54 10 0 (8+1)).length) 2 lastC_calls (by rw [tp]; rfl) t11 g1.1
    (g1.2.1 9 (by decide) (by decide)) g1.2.2.1 (by decide) (by decide) (by decide)
    (by rw [chunks_len_eq]; decide) (by rw [chunks_len_eq]; decide)
    (by rw [chunks_len_eq,chunks_len_eq]; decide)
  have all := join_groups g1 g2 (by decide) (by decide) (by rw [chunks_len_eq]; decide)
  have n4 : setCBlock.res.steps = 4 := rfl
  have c4 : setCBlock.res.cycles = 4 := rfl
  rw [n4,c4] at sv
  have xp' : x.pc = 0x51fc := by rw [xp]; decide
  have e11 : 8+1+2 = 11 := rfl
  rw [e11] at all
  have all' : RowGrp 54 10 0 11 (0xff8e30+8) u x := all
  exact ⟨x,Steps.of_eq ((sv.trans vt).trans tx) broad_cycles broad_cycles,xp',all'⟩

theorem broad_run (h : Schedule im) (hp : s.pc = 0x51b0) (hd : s.getReg .x9 = W 0xff8e30)
    (z : CellRow s 54 10 0) (pad : Pad s) :
    ∃ t, Steps im s 69975 69975 t ∧ t.pc = 0x51fc ∧ t.getReg .x9 = W 0xffcf70 ∧
      DataAt (dpBytes 54 1 11) 0xff8e30 t ∧ Work 0xff8e30 0xffcf70 s t := by
  have sb := symRun_sound resumeCBlock h.resumeC s hp trivial
  let b := resumeCBlock.res.toState s
  have bu := symRun_sound seedCBlock h.seedC b rfl trivial
  obtain ⟨t,ut,tp,t9,_,_,td,tm⟩ := table_body (s:=seedCBlock.res.toState b) (G:=69952)
    h.engine rfl (by rw [show (seedCBlock.res.toState b).getReg .x1 = 0x51c0#64 from rfl];rfl) rfl hd rfl z pad (by decide) (by decide) (by decide)
    (by decide) (by decide) broad_length (fun _ up u11 u9 uc uz => broad_body h up u11 u9 uc uz)
  exact ⟨t,(sb.trans bu).trans ut,tp,t9,td,tm⟩

end ShrincsGolfCandidate.S2769.Machine.DpBoot
