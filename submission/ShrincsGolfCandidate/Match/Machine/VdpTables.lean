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
theorem row_keep {s t : MachineState} {w p j lo n d : Nat} (h : CellRow s w p j)
    (f : MemEqOutside [(scratch (lo+1),scratch (lo+n)+3552),(d,0xffcf70)] s t)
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


theorem plain_run (h : Schedule im) (hp : s.pc = 0x2ae4)
    (ha : s.getReg .x11 = W (scratch 0)) (hd : s.getReg .x9 = W 0xff4a40)
    (hs : Stream s) (h2 : s.getReg .x2 = ptr 0) (h7 : s.getReg .x7 = 1)
    (z : CellRow s 43 11 0) (pad : Pad s) (zall : ∀ m, 1 ≤ m → m ≤ 11 → Zero s m 0) :
    ∃ t, Steps im s 25097 25097 t ∧ t.pc = 0x2ae8 ∧ t.getReg .x9 = W 0xff7b28 ∧
      t.getReg .x2 = ptr 11 ∧ t.getReg .x7 = 1 ∧ Pad t ∧
      (∀ j ≤ 11, CellRow t 43 11 j) ∧ DataAt (dpBytes 43 0 11) 0xff4a40 t ∧
      Work 0xff4a40 0xffcf70 s t := by
  let v := seedABlock.res.toState s
  let u := seedBlock.res.toState v
  have hv : v.getReg .x9 = s.getReg .x9 := rfl
  have hv7 : v.getReg .x7 = s.getReg .x7 := rfl
  have su : Steps im s 4 4 u := (symRun_sound seedABlock h.seedA s hp trivial).trans (symRun_sound seedBlock h.seed v rfl (by
    simp only [seedBlock.res,Result.obligs,Oblig.all,Oblig.holds,Addr.eval,E.eval,hv,hd];decide))
  have um : MemEqOutside [(0xff4a40,0xff4a40+8)] s u := by
    unfold u Result.toState
    apply SymState.memEqOutside (s := v)
    intro kv hk x hx
    simp only [seedBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    subst kv
    simp only [Addr.eval,E.eval,hv,hd,BitVec.add_zero]
    rintro rfl
    exact (by decide : ¬ ((W 0xff4a40).toNat < 0xff4a40 ∨ 0xff4a40+8 ≤ (W 0xff4a40).toNat)) (hx _ (List.mem_cons_self ..))
  have seed : u.getMem (W 0xff4a40) = 1 := by
    simp only [u,Result.toState,SymState.toState_getMem,seedBlock.res,memEval,Addr.eval,E.eval,hv,hv7,hd,h7,BitVec.add_zero,if_true]
  obtain ⟨t,ut,tp,t9,t2,t7,tr,tz,td,tm⟩ := seeded (b:=0) (pc:=0x2ae8) (d:=0xff4a40) (u:=u)
    h.engine (by unfold Encoded;decide +kernel) (by decide) rfl ha
    (by change s.getReg .x9 + 8#64 = _;rw [hd];rfl) hs h2
    (by change s.getReg .x2 + 22#64 = _;rw [h2];rfl) (by rw [show u.getReg .x1 = 0x2ae8#64 from rfl];decide) (by decide) z pad
    (fun j hj => (zall (j+1) (by omega) (by omega)).mono (Nat.zero_le _)) (by decide) (by decide) (by decide) (by decide) (by decide) um seed
  rw [plain_length] at t9
  rw [show groupCost 43 11 0 11 = 25092 by rfl] at ut
  exact ⟨t,su.trans ut,tp,t9,t2,t7.trans h7,tz,tr,td,tm⟩

theorem broad_run (h : Schedule im) (hp : s.pc = 0x2af8)
    (hd : s.getReg .x9 = W 0xff8e30)
    (hs : Stream s) (h2 : s.getReg .x2 = ptr 13) (h7 : s.getReg .x7 = 1)
    (z : CellRow s 54 10 0) (pad : Pad s) (zz : ∀ j < 11, Zero s (j+1) (2*Row2.pairs 54 10 (j+1))) :
    ∃ t, Steps im s 29483 29483 t ∧ t.pc = 0x2b04 ∧ t.getReg .x9 = W 0xffcf70 ∧
      t.getReg .x2 = ptr 24 ∧ t.getReg .x7 = 1 ∧ Pad t ∧
      (∀ j ≤ 11, CellRow t 54 10 j) ∧ DataAt (dpBytes 54 1 11) 0xff8e30 t ∧
      Work 0xff8e30 0xffcf70 s t := by
  let v := seedCBlock.res.toState s
  let u := seedBlock.res.toState v
  have hv : v.getReg .x9 = s.getReg .x9 := rfl
  have hv7 : v.getReg .x7 = s.getReg .x7 := rfl
  have su : Steps im s 6 6 u := (symRun_sound seedCBlock h.seedC s hp trivial).trans (symRun_sound seedBlock h.seed v rfl (by
    simp only [seedBlock.res,Result.obligs,Oblig.all,Oblig.holds,Addr.eval,E.eval,hv,hd];decide))
  have um : MemEqOutside [(0xff8e30,0xff8e30+8)] s u := by
    unfold u Result.toState
    apply SymState.memEqOutside (s := v)
    intro kv hk x hx
    simp only [seedBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    subst kv
    simp only [Addr.eval,E.eval,hv,hd,BitVec.add_zero]
    rintro rfl
    exact (by decide : ¬ ((W 0xff8e30).toNat < 0xff8e30 ∨ 0xff8e30+8 ≤ (W 0xff8e30).toNat)) (hx _ (List.mem_cons_self ..))
  have seed : u.getMem (W 0xff8e30) = 1 := by
    simp only [u,Result.toState,SymState.toState_getMem,seedBlock.res,memEval,Addr.eval,E.eval,hv,hv7,hd,h7,BitVec.add_zero,if_true]
  obtain ⟨t,ut,tp,t9,t2,t7,tr,tz,td,tm⟩ := seeded (b:=13) (pc:=0x2b04) (d:=0xff8e30) (u:=u)
    h.engine (by unfold Encoded;decide +kernel) (by decide) rfl rfl
    (by change s.getReg .x9 + 8#64 = _;rw [hd];rfl) hs h2
    (by change s.getReg .x2 + 22#64 = _;rw [h2];rfl) (by rw [show u.getReg .x1 = 0x2b04#64 from rfl];decide) (by decide) z pad
    zz (by decide) (by decide) (by decide) (by decide) (by decide) um seed
  rw [broad_length] at t9
  rw [show groupCost 54 10 0 11 = 29476 by rfl] at ut
  exact ⟨t,su.trans ut,tp,t9,t2,t7.trans h7,tz,tr,td,tm⟩

theorem middle_run (h : Schedule im) (hp : s.pc = 0x2ae8)
    (hd : s.getReg .x9 = W 0xff7b28) (ra : ∀ j ≤ 11, CellRow s 43 11 j) (pad : Pad s)
    (hs : Stream s) (h2 : s.getReg .x2 = ptr 11) (h7 : s.getReg .x7 = 1) :
    ∃ t, Steps im s 7826 7826 t ∧ t.pc = 0x2af8 ∧ t.getReg .x9 = W 0xff8e30 ∧
      t.getReg .x2 = ptr 13 ∧ t.getReg .x7 = 1 ∧ Pad t ∧
      DataAt middle 0xff7b28 t ∧ Work 0xff7b28 0xffcf70 s t ∧
      (∀ j ≤ 9, CellRow t 43 11 j) := by
  let u := resumeBBlock.res.toState s
  have su : Steps im s 4 4 u := symRun_sound resumeBBlock h.resumeB s hp trivial
  obtain ⟨t,ut,tp,t9,t2,t7,_,tz,td,tm⟩ := group (s:=u) (b:=11) (n:=2) (lo:=9) (w:=43) (p:=9)
    (pc:=0x2af8) (d:=0xff7b28) h.engine (by unfold Encoded;decide +kernel) (by decide)
    rfl rfl hd hs h2 (by change s.getReg .x2 + 4#64 = _;rw [h2];rfl) (by rw [show u.getReg .x1 = 0x2af8#64 from rfl];decide) (by decide) (by decide)
    (ra 9 (by decide)) pad
    (fun j hj => by
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact zero_of_row (ra 10 (by decide)) (by decide) (by decide)
      · exact zero_top (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [show groupCost 43 9 9 2 = 7821 by rfl] at ut
  rw [tailB_length] at t9
  rw [tail_start]
  refine ⟨t,su.trans ut,tp,t9,t2,t7.trans h7,tz,td,?_,fun j hj => row_keep (ra j (by omega)) tm (by omega) (by decide) (by decide)⟩
  intro x hx
  apply tm
  simp [scratch] at hx ⊢
  omega

end ShrincsGolfCandidate.S2769.Machine.Vdp
