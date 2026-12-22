-- Modified 2026-12-22 (Yukon, HTV relink; ours)
-- Modified 2026-12-22 (Yukon, B44: relinked; ours)
-- Modified 2026-12-21 (v234, row2: fuse paired rows with packed stores, encode the schedule, reuse rank cursors and delay the mask, following #7b (idea: RKursatV, submission 0ba8e4cd) and EV (idea: ty-perbole, submission e4c66d28)): verify 8,941 -> 8,841 B, VF_OWN 256,911 -> 249,373, total 33,505.
-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Modified 2026-12-20 (Yukon, EV: the verifier's fold-table generator drops its final zero store and pointer step, the pointer step moving into the packed-key routine's spare word before the second call; idea: ty-perbole, submission e4c66d28): verify 9,032 -> 9,024 B, VF_OWN -3
-- Modified 2026-12-19 (Yukon, C16: the suffix decoder's unrolled digit scripts become a 64-byte op table read by a 17-word interpreter, with an 8-word entry stub copying the table to 0xfc0; idea: RKursatV, submission 979dcf0d (change 16)): verify 9,312 -> 9,032 B, VF_OWN +355
-- Modified 2026-12-19 (Yukon, C15: one field loop serves the unpacker's 133 chain fields, top quotient and four carried quotients, and the code behind it moves down 61 words; idea: RKursatV, submission 979dcf0d (change 15)): verify 9,556 -> 9,312 B, VF_OWN +78
-- Modified 2026-12-19 (Yukon, TL: the verifier fold's ten unrolled tree-word stores become a 3-word loop and the fold tail and boot code shift up 7 words; idea: RKursatV, submission 0ba8e4cd): verify 9,584 -> 9,556 B, VF_OWN +80
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-19 (Yukon, CL-b: the fold's 26 freed words are cashed, the code behind them moves up 0x68 bytes; idea: RKursatV, submission 0ba8e4cd): fold-tail and boot addresses -0x68, moved jumps re-encoded
-- Modified 2026-12-19 (Yukon, #7b: the row routine falls into the quad loop and the plain copy loop; the bulk copy and the `jal x3`/`jalr x3` pair go; idea: RKursatV, submission 0ba8e4cd): addresses -8; tables_run +12436
-- Modified 2026-12-18 (Yukon, V-r: the quad loop stops at the first zero fourth sum; idea: sharpbound, PR 1010, submission aae8d763-6749-40e8-bedc-5e2662638915, implemented from its note only): the table phase takes 56,639 steps (was 77,425); it takes zero rows 1..11.
-- Modified 2026-12-18 (Yukon, V14: start-up prepare words in ht_verify's dead words; RKursatV, submission b9562a43): the table schedule moved down 6 words.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): the verifier tables take 77,425 steps (was 80,065; 24 row calls, 110 fewer each).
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


theorem tables_run {im : Image} {s : MachineState} (h : Schedule im) (hp : s.pc = 0x2ae4)
    (ha : s.getReg .x11 = W (scratch 0)) (hd : s.getReg .x9 = W 0xff4a40)
    (hs : Stream s) (h2 : s.getReg .x2 = ptr 0) (h7 : s.getReg .x7 = 1)
    (z : ∀ w p, CellRow s w p 0) (pad : Pad s) (zall : ∀ m, 1 ≤ m → m ≤ 11 → Zero s m 0) :
    ∃ t, Steps im s 62407 62407 t ∧ t.pc = 0x2ba0 ∧
      t.getReg .x2 = 0xfffd24 ∧ t.getReg .x9 = 0xffcf70 ∧
      DataAt tables 0xff4a40 t ∧ Work 0xff4a40 0xffcf70 s t := by
  obtain ⟨u,su,up,u9,u2,u7,uz,ur,ud,um⟩ := plain_run h hp ha hd hs h2 h7 (z 43 11) pad zall
  have us := stream_keep hs (t:=u) (fun x hx => um x (by simp [scratch];omega))
  obtain ⟨v,uv,vp,v9,v2,v7,vz,vd,vm,va⟩ := middle_run h up u9 ur uz us u2 u7
  have x := um.link vm (by decide)
  have vs := stream_keep hs (t:=v) (fun a ha => x a (by simp [scratch];omega))
  have key : ∀ j < 8, dpDegree 43 11 (j+1) < 2*Row2.pairs 54 10 (j+1) := by decide
  have top : ∀ j < 11, 8 ≤ j → 444 ≤ 2*Row2.pairs 54 10 (j+1) := by decide
  have zc : ∀ j < 11, Zero v (j+1) (2*Row2.pairs 54 10 (j+1)) := by
    intro j hj
    by_cases a : j < 8
    · exact zero_of_row (va (j+1) (by omega)) (by decide) (key j a)
    · exact zero_top (top j hj (by omega))
  obtain ⟨t,vt,tp,t9,t2,_,_,_,td,tm⟩ := broad_run h vp v9 vs v2 v7 (x.base (z 54 10) (by decide)) vz zc
  have y := vm.link tm (by decide)
  have dl := y.keep ud (by decide) (by rw [plain_bytes]) (by decide)
  have dm := tm.keep vd (by decide) (by rw [middle_bytes]) (by decide)
  have both := joinData dl dm (by rw [plain_bytes]) (by rw [plain_bytes])
  have exit := symRun_sound toRankBlock h.toRank t tp trivial
  refine ⟨t |> toRankBlock.res.toState,((su.trans uv).trans vt).trans exit,rfl,t2,t9,?_,x.link tm (by decide)⟩
  exact joinData both td (by rw [List.length_append,plain_bytes,DpBoot.middle_bytes])
    (by rw [List.length_append,plain_bytes,DpBoot.middle_bytes])

end ShrincsGolfCandidate.S2769.Machine.Vdp
