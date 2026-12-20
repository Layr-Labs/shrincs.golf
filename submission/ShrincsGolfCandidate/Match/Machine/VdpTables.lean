-- Modified 2026-12-19 (Yukon, merge M10: RKursatV's verifier from PR 1042 (0ba8e4cd) on prasincs's PR 1043 (858159ac)): this file is the PR 1042 version, for RKursatV's verifier (2,224 code words + 736 data bytes = 9,632 bytes); it replaces the PR 1043 version together with its header lines.
-- Modified 2026-12-19 (Yukon, verify L): the schedule moved 88 words up (0x2f98 .. 0x2fe8).
-- Modified 2026-12-19 (Yukon, verify V2): the passes take 26,397, 8,894 and 32,378 steps (two and one jumps).
-- Modified 2026-12-19 (Yukon, verify V1): the schedule moved by 1 word; the passes take 26,395, 8,893 and 32,378 steps and take `Stale` for their rows; `plain_run` returns every width-43 row and `middle_run` keeps rows 0..9.
-- Modified 2026-12-18 (Yukon, merge M8: RKursatV's verifier from PR 1029 (b9562a43)): this file is RKursatV's PR 1029 version (verify foldhole, tramp and psplit); verifier 2,371 code words + 960 data bytes = 10,444 bytes.
-- Modified 2026-12-18 (Yukon, verify psplit): the table schedule moved down by 6 words.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): the table groups take 34,314, 7,208 and 35,903 steps (110 fewer per row call: the quad loop stops at an end pointer).
-- Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
-- Modified 2026-12-16 by ty-perbole. Count plain and table pairs, join parity paths.
-- Modified 2026-12-16 by ty-perbole. Adapt Sikloon-btc PR 994 (9a7f6b94) path schedules to a shorter fold and packed startup.
-- Modified 2026-12-16. Count the mask loop and share the pair-output routines.
-- Modified 2026-12-16. Share the indexed verifier-chain loads and setup, then relocate startup.
-- Modified 2026-12-16. Rebase prasincs PR 992 boot loops on PiHiker PR 993 key generation and short verifier.
-- Modified 2026-12-16. Rebase prasincs PR 992 P3/P4 verifier loops onto Sikloon-btc PR 991 and adjust handoff, cycle counts and size.
-- Modified 2026-12-16 (Yukon, digit calls): the verifier code behind the suffix groups moved down by 122 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, scan loop): the verifier code behind the long-division scan moved down by 210 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, limb loop): the verifier code behind the suffix limb copy moved down by 250 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, group loop): the verifier code behind the suffix groups moved down by 580 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, link P4): constant-step loop for the width-43 row table; base Yukon link P3 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P3): verifier row-call block as counted loops; base Yukon link P2 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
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

/-- Width 43 rows 0..10 after the seed: loop registers, ten looped rows, row 10. -/
theorem plain_body (h : Schedule im) {u : MachineState} (up : u.pc = 0x2204)
    (u11 : u.getReg .x11 = W (scratch 0)) (u9 : u.getReg .x9 = W (0xff4a40+8))
    (uc : CellRow u 43 11 0) (uz : Pad u) (uf : ∀ j, 0 < j → j ≤ 11 → Stale 43 11 j u) :
    ∃ t, Steps im u 26387 26387 t ∧ t.pc = 0x1fe0 ∧ RowGrp 43 11 0 11 (0xff4a40+8) u t := by
  have sv := symRun_sound setABlock h.setA u up trivial
  have sj := symRun_sound jumpABlock h.jumpA (setABlock.res.toState u) rfl trivial
  obtain ⟨hd0,hd1,hd2,hd3,hd4,hd5,hd6⟩ := loopA_head
  obtain ⟨t,vt,tp,t11,g1⟩ := loopK_all (s:=jumpABlock.res.toState (setABlock.res.toState u)) h.engine h.loopA hd0 hd1 hd2
    hd3 hd4 hd5 hd6 (lo:=0) (d:=0xff4a40+8) (L:=232) 9 loopA_spans loopA_last rfl
    u11 u9 rfl rfl uc uz (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [chunks_len_eq]; decide) (by decide) (fun j h1 h2 => uf j h1 (by omega))
  have sl := symRun_sound jumpLBlock h.jumpL t (by rw [tp]; rfl) trivial
  obtain ⟨x,tx,xp,g2⟩ := rows_grp (s:=jumpLBlock.res.toState t) h.engine h.lastA (lo:=10)
    (d:=0xff4a40+8+(chunks 43 11 0 (9+1)).length) 1 lastA_calls rfl t11 g1.1
    (g1.2.1 10 (by decide) (by decide)) g1.2.2.1 (by decide) (by decide) (by decide)
    (by rw [chunks_len_eq]; decide) (by rw [chunks_len_eq]; decide)
    (by rw [chunks_len_eq,chunks_len_eq]; decide)
    (fun j h1 h2 => stale_keep g1.2.2.2.2 (uf j (by omega) (by omega)) (by omega) (by omega) (by decide))
  have g2' : RowGrp 43 11 10 1 (0xff4a40+8+(chunks 43 11 0 (9+1)).length) t x :=
    ⟨g2.1, g2.2.1, g2.2.2.1, g2.2.2.2.1, fun a ha => g2.2.2.2.2 a ha⟩
  have all := join_groups g1 g2' (by decide) (by decide) (by rw [chunks_len_eq]; decide)
  have n2 : setABlock.res.steps = 2 := rfl
  have c2 : setABlock.res.cycles = 2 := rfl
  have n1 : jumpABlock.res.steps = 1 := rfl
  have c1 : jumpABlock.res.cycles = 1 := rfl
  have m1 : jumpLBlock.res.steps = 1 := rfl
  have d1 : jumpLBlock.res.cycles = 1 := rfl
  rw [n2,c2] at sv
  rw [n1,c1] at sj
  rw [m1,d1] at sl
  have xp' : x.pc = 0x1fe0 := by rw [xp]; decide
  have e11 : 9+1+1 = 11 := rfl
  rw [e11] at all
  have all' : RowGrp 43 11 0 11 (0xff4a40+8) u x := all
  have pc := plain_cycles
  exact ⟨x,Steps.of_eq ((((sv.trans sj).trans vt).trans sl).trans tx) (by omega) (by omega),xp',all'⟩

theorem plain_run (h : Schedule im) (hp : s.pc = 0x21fc)
    (ha : s.getReg .x11 = W (scratch 0)) (hd : s.getReg .x9 = W 0xff4a40)
    (z : CellRow s 43 11 0) (pad : Pad s) (fresh : ∀ j, 0 < j → j ≤ 11 → Stale 43 11 j s) :
    ∃ t, Steps im s 26397 26397 t ∧ t.pc = 0x1fe0 ∧ t.getReg .x9 = W 0xff7b28 ∧ Pad t ∧
      CellRow t 43 9 9 ∧ (∀ j ≤ 11, CellRow t 43 11 j) ∧ DataAt (dpBytes 43 0 11) 0xff4a40 t ∧
      Work 0xff4a40 0xff7b28 s t := by
  have su := symRun_sound seedABlock h.seedA s hp trivial
  obtain ⟨t,ut,tp,t9,tz,tr,td,tm⟩ := table_body (s:=seedABlock.res.toState s) (G:=26387)
    h.engine rfl (by rw [show (seedABlock.res.toState s).getReg .x1 = 0x2204#64 from rfl];rfl) ha hd rfl z pad (by decide) (by decide) (by decide)
    (by decide) (by decide) plain_length fresh
    (fun _ up u11 u9 uc uz uf => plain_body h up u11 u9 uc uz uf)
  exact ⟨t,su.trans ut,tp,t9,tz,tr 9 (by decide),tr,td,tm⟩

theorem middle_run (h : Schedule im) (hp : s.pc = 0x1fe0)
    (hd : s.getReg .x9 = W 0xff7b28) (z : CellRow s 43 9 9) (pad : Pad s)
    (low : ∀ j ≤ 9, CellRow s 43 11 j) (fresh : ∀ j, 9 < j → j ≤ 11 → Stale 43 9 j s) :
    ∃ t, Steps im s 8894 8894 t ∧ t.pc = 0x2eec ∧ t.getReg .x9 = W 0xff8e30 ∧ Pad t ∧
      (∀ j ≤ 9, CellRow t 43 11 j) ∧ CellRow t 43 9 10 ∧ CellRow t 43 9 11 ∧
      DataAt middle 0xff7b28 t ∧ Work 0xff7b28 0xff8e30 s t := by
  have su := symRun_sound resumeBBlock h.resumeB s hp trivial
  obtain ⟨t,ut,tp,_,t9,tc,tz,td,tm⟩ := rows (s:=resumeBBlock.res.toState s)
    h.engine h.tailB 2 tailB_calls rfl rfl hd z pad (by decide) (by decide)
    (by decide) (by decide) (by decide) (by rw [tailB_length];decide) fresh
  rw [tailB_cycles] at ut
  rw [tailB_length] at t9 tm
  rw [tail_start]
  have keep : ∀ j ≤ 9, CellRow t 43 11 j := by
    intro j hj i hi
    have x : (W (scratch j + 8*i)).toNat = scratch j + 8*i :=
      bv_ofNat_toNat_of_lt (by unfold scratch;omega)
    rw [tm _ (by simp only [List.forall_mem_cons,x]; exact
      ⟨.inl (by unfold scratch;omega),.inl (by unfold scratch;omega),by simp⟩)]
    exact low j hj i hi
  have sj := symRun_sound jumpBBlock h.jumpB t (by rw [tp]; rfl) trivial
  have n1 : jumpBBlock.res.steps = 1 := rfl
  have c1 : jumpBBlock.res.cycles = 1 := rfl
  rw [n1,c1] at sj
  refine ⟨jumpBBlock.res.toState t,(su.trans ut).trans sj,rfl,t9,tz,keep,tc 10 (by decide) (by decide),
    tc 11 (by decide) (by decide),td,?_⟩
  intro x hx
  apply tm
  simp [scratch] at hx ⊢
  omega

/-- Width 54 rows 0..10 after the seed: loop registers, nine looped rows, rows 9 and 10. -/
theorem broad_body (h : Schedule im) {u : MachineState} (up : u.pc = 0x2efc)
    (u11 : u.getReg .x11 = W (scratch 0)) (u9 : u.getReg .x9 = W (0xff8e30+8))
    (uc : CellRow u 54 10 0) (uz : Pad u) (uf : ∀ j, 0 < j → j ≤ 11 → Stale 54 10 j u) :
    ∃ t, Steps im u 32366 32366 t ∧ t.pc = 0x2f3c ∧ RowGrp 54 10 0 11 (0xff8e30+8) u t := by
  have sv := symRun_sound setCBlock h.setC u up trivial
  obtain ⟨hd0,hd1,hd2,hd3,hd4,hd5,hd6⟩ := loopC_head
  obtain ⟨t,vt,tp,t11,g1⟩ := loop_all (s:=setCBlock.res.toState u) h.engine h.loopC hd0 hd1 hd2
    hd3 hd4 hd5 hd6 (lo:=0) (d:=0xff8e30+8) (v:=27) (c:=53) (L:=266) 8 loopC_spans loopC_last rfl
    u11 u9 rfl rfl rfl rfl uc uz (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [chunks_len_eq]; decide) (by decide) (by decide) (by decide)
    (fun j h1 h2 => uf j h1 (by omega))
  obtain ⟨x,tx,xp,g2⟩ := rows_grp (s:=t) h.engine h.lastC (lo:=9)
    (d:=0xff8e30+8+(chunks 54 10 0 (8+1)).length) 2 lastC_calls (by rw [tp]; rfl) t11 g1.1
    (g1.2.1 9 (by decide) (by decide)) g1.2.2.1 (by decide) (by decide) (by decide)
    (by rw [chunks_len_eq]; decide) (by rw [chunks_len_eq]; decide)
    (by rw [chunks_len_eq,chunks_len_eq]; decide)
    (fun j h1 h2 => stale_keep g1.2.2.2.2 (uf j (by omega) (by omega)) (by omega) (by omega) (by decide))
  have all := join_groups g1 g2 (by decide) (by decide) (by rw [chunks_len_eq]; decide)
  have n4 : setCBlock.res.steps = 4 := rfl
  have c4 : setCBlock.res.cycles = 4 := rfl
  rw [n4,c4] at sv
  have xp' : x.pc = 0x2f3c := by rw [xp]; decide
  have e11 : 8+1+2 = 11 := rfl
  rw [e11] at all
  have all' : RowGrp 54 10 0 11 (0xff8e30+8) u x := all
  exact ⟨x,Steps.of_eq ((sv.trans vt).trans tx) broad_cycles broad_cycles,xp',all'⟩

theorem broad_run (h : Schedule im) (hp : s.pc = 0x2eec) (hd : s.getReg .x9 = W 0xff8e30)
    (z : CellRow s 54 10 0) (pad : Pad s) (fresh : ∀ j, 0 < j → j ≤ 11 → Stale 54 10 j s) :
    ∃ t, Steps im s 32378 32378 t ∧ t.pc = 0x2f3c ∧ t.getReg .x9 = W 0xffcf70 ∧
      DataAt (dpBytes 54 1 11) 0xff8e30 t ∧ Work 0xff8e30 0xffcf70 s t := by
  have sb := symRun_sound resumeCBlock h.resumeC s hp trivial
  let b := resumeCBlock.res.toState s
  have bu := symRun_sound seedCBlock h.seedC b rfl trivial
  obtain ⟨t,ut,tp,t9,_,_,td,tm⟩ := table_body (s:=seedCBlock.res.toState b) (G:=32366)
    h.engine rfl (by rw [show (seedCBlock.res.toState b).getReg .x1 = 0x2efc#64 from rfl];rfl) rfl hd rfl z pad (by decide) (by decide) (by decide)
    (by decide) (by decide) broad_length fresh
    (fun _ up u11 u9 uc uz uf => broad_body h up u11 u9 uc uz uf)
  exact ⟨t,(sb.trans bu).trans ut,tp,t9,td,tm⟩


end ShrincsGolfCandidate.S2769.Machine.Vdp
