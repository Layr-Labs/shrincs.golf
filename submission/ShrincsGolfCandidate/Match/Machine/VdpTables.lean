-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Modified 2026-12-20 (Yukon, EV: the verifier's fold-table generator drops its final zero store and pointer step, the pointer step moving into the packed-key routine's spare word before the second call; idea: ty-perbole, submission e4c66d28): verify 9,032 -> 9,024 B, VF_OWN -3
-- Modified 2026-12-19 (Yukon, C16: the suffix decoder's unrolled digit scripts become a 64-byte op table read by a 17-word interpreter, with an 8-word entry stub copying the table to 0xfc0; idea: RKursatV, submission 979dcf0d (change 16)): verify 9,312 -> 9,032 B, VF_OWN +355
-- Modified 2026-12-19 (Yukon, C15: one field loop serves the unpacker's 133 chain fields, top quotient and four carried quotients, and the code behind it moves down 61 words; idea: RKursatV, submission 979dcf0d (change 15)): verify 9,556 -> 9,312 B, VF_OWN +78
-- Modified 2026-12-19 (Yukon, TL: the verifier fold's ten unrolled tree-word stores become a 3-word loop and the fold tail and boot code shift up 7 words; idea: RKursatV, submission 0ba8e4cd): verify 9,584 -> 9,556 B, VF_OWN +80
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-19 (Yukon, CL-b: the fold's 26 freed words are cashed, the code behind them moves up 0x68 bytes; idea: RKursatV, submission 0ba8e4cd): fold-tail and boot addresses -0x68, moved jumps re-encoded
-- Modified 2026-12-19 (Yukon, #7b: the row routine falls into the quad loop and the plain copy loop; the bulk copy and the `jal x3`/`jalr x3` pair go; idea: RKursatV, submission 0ba8e4cd): addresses -8; table passes cost the #7b copies
-- Modified 2026-12-18 (Yukon, V-r: the quad loop stops at the first zero fourth sum; idea: sharpbound, PR 1010, submission aae8d763-6749-40e8-bedc-5e2662638915, implemented from its note only): the table groups take 22,359, 7,299 and 26,981 steps; they take `Zero` facts for the rows they write: all-zero rows for the first, the first group's rows 10 and 11 for the second, its rows 1..8 for the third (`row_keep`, new).
-- Modified 2026-12-18 (Yukon, V14: start-up prepare words in ht_verify's dead words; RKursatV, submission b9562a43): the table schedule moved down 6 words.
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

/-- Yukon V-r: a row in a slot below the rows a call writes keeps its cells. -/
theorem row_keep {s t : MachineState} {w p j lo n d len : Nat} (h : CellRow s w p j)
    (f : MemEqOutside [(scratch (lo+1),scratch (lo+n)+3552),(d,d+len)] s t)
    (hj : j ≤ lo) (hl : lo ≤ 11) (hd : 0xff4a40 ≤ d) : CellRow t w p j := by
  intro i hi
  have x : (W (scratch j + 8*i)).toNat = scratch j + 8*i :=
    bv_ofNat_toNat_of_lt (by unfold scratch;omega)
  rw [f (W (scratch j + 8*i)) (by
    simp only [List.forall_mem_cons,x]
    exact ⟨Or.inl (by unfold scratch;omega),Or.inl (by unfold scratch;omega),by simp⟩)]
  exact h i hi

def middle : List Byte := (dpBytes 43 2 11).drop 7640

theorem tail_start : middle = chunks 43 9 9 2 := by
  have d : dpBytes 43 2 11 = dpPack 43 9 (widths 43 9 (9+2)) := rfl
  have l : (dpPack 43 9 (widths 43 9 9)).length = 7640 := by
    rw [dpPack_length,widths_length]
    rfl
  rw [middle,d,chunks_pack,← l,List.drop_left]

theorem plain_body (h : Schedule im) {u : MachineState} (up : u.pc = 0x2cd4)
    (u11 : u.getReg .x11 = W (scratch 0)) (u9 : u.getReg .x9 = W (0xff4a40+8))
    (uc : CellRow u 43 11 0) (uz : Pad u) (zz : ∀ j < 11, Zero u (j+1) (4*quads 43 11 j)) :
    ∃ t, Steps im u 26887 26887 t ∧ t.pc = 0x2cfc ∧ RowGrp 43 11 0 11 (0xff4a40+8) u t := by
  have sv := symRun_sound setABlock h.setA u up trivial
  obtain ⟨hd0,hd1,hd2,hd3,hd4,hd5,hd6⟩ := loopA_head
  obtain ⟨t,vt,tp,t11,g1⟩ := loopK_all (s:=setABlock.res.toState u) h.engine h.loopA hd0 hd1 hd2
    hd3 hd4 hd5 hd6 (lo:=0) (d:=0xff4a40+8) (L:=232) 9 loopA_spans loopA_last rfl
    u11 u9 rfl rfl uc uz (fun j hj => by simp only [Nat.zero_add]; exact zz j (by omega))
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [chunks_len_eq]; decide) (by decide)
  obtain ⟨x,tx,xp,g2⟩ := rows_grp (s:=t) h.engine h.lastA (lo:=10)
    (d:=0xff4a40+8+(chunks 43 11 0 (9+1)).length) 1 lastA_calls (by rw [tp]; rfl) t11 g1.1
    (g1.2.1 10 (by decide) (by decide)) g1.2.2.1
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      exact zero_keep (zz 10 (by decide)) g1.2.2.2.2 (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)
    (by rw [chunks_len_eq]; decide) (by rw [chunks_len_eq]; decide)
    (by rw [chunks_len_eq,chunks_len_eq]; decide)
  have all := join_groups g1 g2 (by decide) (by decide) (by rw [chunks_len_eq]; decide)
  have n2 : setABlock.res.steps = 2 := rfl
  have c2 : setABlock.res.cycles = 2 := rfl
  rw [n2,c2] at sv
  have xp' : x.pc = 0x2cfc := by rw [xp]; decide
  have e11 : 9+1+1 = 11 := rfl
  rw [e11] at all
  have all' : RowGrp 43 11 0 11 (0xff4a40+8) u x := all
  exact ⟨x,Steps.of_eq ((sv.trans vt).trans tx) plain_cycles plain_cycles,xp',all'⟩

theorem plain_run (h : Schedule im) (hp : s.pc = 0x2ccc)
    (ha : s.getReg .x11 = W (scratch 0)) (hd : s.getReg .x9 = W 0xff4a40)
    (z : CellRow s 43 11 0) (pad : Pad s) (zall : ∀ m, 1 ≤ m → m ≤ 11 → Zero s m 0) :
    ∃ t, Steps im s 26897 26897 t ∧ t.pc = 0x2cfc ∧ t.getReg .x9 = W 0xff7b28 ∧ Pad t ∧
      (∀ j ≤ 11, CellRow t 43 11 j) ∧ DataAt (dpBytes 43 0 11) 0xff4a40 t ∧
      Work 0xff4a40 0xff7b28 s t := by
  have su := symRun_sound seedABlock h.seedA s hp trivial
  obtain ⟨t,ut,tp,t9,tz,tr,td,tm⟩ := table_body (s:=seedABlock.res.toState s) (G:=26887)
    h.engine rfl (by rw [show (seedABlock.res.toState s).getReg .x1 = 0x2cd4#64 from rfl];rfl) ha hd rfl z pad
    (fun j hj => (zall (j+1) (by omega) (by omega)).mono (Nat.zero_le _))
    (by decide) (by decide) (by decide)
    (by decide) (by decide) plain_length
    (fun _ up u11 u9 uc uz uzz => plain_body h up u11 u9 uc uz uzz)
  exact ⟨t,su.trans ut,tp,t9,tz,tr,td,tm⟩

theorem middle_run (h : Schedule im) (hp : s.pc = 0x2cfc)
    (hd : s.getReg .x9 = W 0xff7b28) (ra : ∀ j ≤ 11, CellRow s 43 11 j) (pad : Pad s) :
    ∃ t, Steps im s 9099 9099 t ∧ t.pc = 0x2d1c ∧ t.getReg .x9 = W 0xff8e30 ∧ Pad t ∧
      DataAt middle 0xff7b28 t ∧ Work 0xff7b28 0xff8e30 s t ∧
      (∀ j ≤ 9, CellRow t 43 11 j) := by
  have su := symRun_sound resumeBBlock h.resumeB s hp trivial
  obtain ⟨t,ut,tp,_,t9,_,tz,td,tm⟩ := rows (s:=resumeBBlock.res.toState s)
    h.engine h.tailB 2 tailB_calls rfl rfl hd (ra 9 (by decide)) pad
    (fun j hj => by
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact zero_of_row (ra 10 (by decide)) (by decide) (by decide)
      · exact zero_top (by decide))
    (by decide) (by decide)
    (by decide) (by decide) (by decide) (by rw [tailB_length];decide)
  rw [tailB_cycles] at ut
  rw [tailB_length] at t9 tm
  rw [tail_start]
  refine ⟨t,su.trans ut,tp,t9,tz,td,?_,fun j hj => row_keep (ra j (by omega)) tm (by omega) (by decide) (by decide)⟩
  intro x hx
  apply tm
  simp [scratch] at hx ⊢
  omega

theorem broad_body (h : Schedule im) {u : MachineState} (up : u.pc = 0x2d2c)
    (u11 : u.getReg .x11 = W (scratch 0)) (u9 : u.getReg .x9 = W (0xff8e30+8))
    (uc : CellRow u 54 10 0) (uz : Pad u) (zz : ∀ j < 11, Zero u (j+1) (4*quads 54 10 j)) :
    ∃ t, Steps im u 33067 33067 t ∧ t.pc = 0x2d6c ∧ RowGrp 54 10 0 11 (0xff8e30+8) u t := by
  have sv := symRun_sound setCBlock h.setC u up trivial
  obtain ⟨hd0,hd1,hd2,hd3,hd4,hd5,hd6⟩ := loopC_head
  obtain ⟨t,vt,tp,t11,g1⟩ := loop_all (s:=setCBlock.res.toState u) h.engine h.loopC hd0 hd1 hd2
    hd3 hd4 hd5 hd6 (lo:=0) (d:=0xff8e30+8) (v:=27) (c:=53) (L:=266) 8 loopC_spans loopC_last rfl
    u11 u9 rfl rfl rfl rfl uc uz (fun j hj => by simp only [Nat.zero_add]; exact zz j (by omega))
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [chunks_len_eq]; decide) (by decide) (by decide) (by decide)
  obtain ⟨x,tx,xp,g2⟩ := rows_grp (s:=t) h.engine h.lastC (lo:=9)
    (d:=0xff8e30+8+(chunks 54 10 0 (8+1)).length) 2 lastC_calls (by rw [tp]; rfl) t11 g1.1
    (g1.2.1 9 (by decide) (by decide)) g1.2.2.1
    (fun j hj => zero_keep (zz (9+j) (by omega)) g1.2.2.2.2 (by omega) (by omega) (by decide))
    (by decide) (by decide) (by decide)
    (by rw [chunks_len_eq]; decide) (by rw [chunks_len_eq]; decide)
    (by rw [chunks_len_eq,chunks_len_eq]; decide)
  have all := join_groups g1 g2 (by decide) (by decide) (by rw [chunks_len_eq]; decide)
  have n4 : setCBlock.res.steps = 4 := rfl
  have c4 : setCBlock.res.cycles = 4 := rfl
  rw [n4,c4] at sv
  have xp' : x.pc = 0x2d6c := by rw [xp]; decide
  have e11 : 8+1+2 = 11 := rfl
  rw [e11] at all
  have all' : RowGrp 54 10 0 11 (0xff8e30+8) u x := all
  exact ⟨x,Steps.of_eq ((sv.trans vt).trans tx) broad_cycles broad_cycles,xp',all'⟩

theorem broad_run (h : Schedule im) (hp : s.pc = 0x2d1c) (hd : s.getReg .x9 = W 0xff8e30)
    (z : CellRow s 54 10 0) (pad : Pad s) (zz : ∀ j < 11, Zero s (j+1) (4*quads 54 10 j)) :
    ∃ t, Steps im s 33079 33079 t ∧ t.pc = 0x2d6c ∧ t.getReg .x9 = W 0xffcf70 ∧
      DataAt (dpBytes 54 1 11) 0xff8e30 t ∧ Work 0xff8e30 0xffcf70 s t := by
  have sb := symRun_sound resumeCBlock h.resumeC s hp trivial
  let b := resumeCBlock.res.toState s
  have bu := symRun_sound seedCBlock h.seedC b rfl trivial
  obtain ⟨t,ut,tp,t9,_,_,td,tm⟩ := table_body (s:=seedCBlock.res.toState b) (G:=33067)
    h.engine rfl (by rw [show (seedCBlock.res.toState b).getReg .x1 = 0x2d2c#64 from rfl];rfl) rfl hd rfl z pad
    zz (by decide) (by decide) (by decide)
    (by decide) (by decide) broad_length (fun _ up u11 u9 uc uz uzz => broad_body h up u11 u9 uc uz uzz)
  exact ⟨t,(sb.trans bu).trans ut,tp,t9,td,tm⟩


end ShrincsGolfCandidate.S2769.Machine.Vdp
