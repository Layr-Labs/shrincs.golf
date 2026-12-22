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
-- Modified 2026-12-19 (Yukon, #7b: the row routine falls into the quad loop and the plain copy loop; the bulk copy and the `jal x3`/`jalr x3` pair go; idea: RKursatV, submission 0ba8e4cd): addresses -8
-- Modified 2026-12-18 (Yukon, V-t: the verifier's fold tables from 36 descriptor bytes (idea: kasimir47, submission 6439128f; RKursatV's table generator, PR 998, submission 61aa268a)): `init_prefix`/`copy_prefix` take the fold tables as already written (no fold stream): 11 steps; x9 = 0xff4a40 from the prepare words.
-- Modified 2026-12-18 (Yukon, V-r: the quad loop stops at the first zero fourth sum; idea: sharpbound, PR 1010, submission aae8d763-6749-40e8-bedc-5e2662638915, implemented from its note only): `copy_prefix` also gives zero scratch rows 1..11.
-- Modified 2026-12-18 (Yukon, V14: start-up prepare words in ht_verify's dead words; RKursatV, submission b9562a43): the prepare block runs from 0x1c70 (ht_verify's dead words) via 0x1d04 to the marker store at 0x2e30 (11 steps); the copy returns to 0x2e3c.
-- Modified 2026-12-18 (Yukon, V12: start-up fold body in the packed-key routine's dead words; RKursatV, submission b9562a43): the prepare block calls the fold body at 0x20d4.
-- Modified 2026-12-18 (Yukon, Q6 = P6 = Y6 on PR 1018: verifier info rows as a byte stream): verifier pcs behind the tail unpacker moved up 8 bytes; the fold body is at 0x3414; the verifier stores the 72 info rows as header nibbles and big-endian bytes (cut C5): disk 960 bytes at 0xfffc40, verifier 10,528 bytes.
-- Modified 2026-12-18 (Yukon, Q3 = P3 = Y3 on PR 1018: verifier rounds generator): verifier pcs behind the tail unpacker moved up 40 bytes; the fold body is at 0x340c; the verifier stores round rows 0, 1, 2 and 14 and generates rows 3..13 at start-up (cut C3): disk 1,440 bytes at 0xfffa60, verifier 10,912 bytes.
-- Modified 2026-12-18 (Yukon, Q2 = P2 = Y2 on PR 1018: verifier info rows copy): verifier pcs behind the tail unpacker moved up 64 bytes; the fold body is at 0x33e4; the verifier stores info rows 0..31 and 48..71 and copies rows 32..47 from rows 0..15 at start-up (cut C4): disk 1,520 bytes at 0xfffa10, verifier 10,952 bytes.
-- Modified 2026-12-18 (Yukon, Q1 = P1 = Y1 on PR 1018: verifier divisor fill): verifier pcs behind the tail unpacker moved up 36 bytes (dictionary loop 40); the fold body is at 0x33a4; the verifier stores divisors 0..9, 41, 42 and fills the 32 equal cells 9..40 at start-up (cut C2): disk 1,648 bytes at 0xfff990, verifier 11,016 bytes.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): the decoded fold stream starts at 0xfff630 and the fold body moved to 0x3380.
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
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Share the verifier's two WOTS loop bodies with an x1 return link.
-- Modified 2026-12-16 by PiHiker. Initialize scratch and reconstruct the 3504-byte fold prefix.
import ShrincsGolfCandidate.Match.Machine.VdpSchedule

namespace ShrincsGolfCandidate.S2769.Machine.Vdp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (saved ScanRegs Apart read_away Pad CellRow scratch window runVal pad_write
  segment emit_segment spanBounds segment_length last)

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000



variable {im : Image} {s t : MachineState}

def Blank (s : MachineState) :=
  ∀ q, 0xfe05f0 ≤ q → q < 0xff3c90 → s.getMem (W q) = 0#64

/-- The fold tables are already in place (Yukon V-t). Initialize the constant row and point x9 at the
end of the tables. -/
theorem init_prefix (h : Schedule im) (hp : s.pc = 0x1b98) :
    ∃ u, Steps im s 9 9 u ∧ u.pc = 0x2ae4 ∧
      u.getReg .x9 = W 0xff4a40 ∧ u.getReg .x11 = W (scratch 0) ∧
      u.getMem (W (scratch 0)) = 1#64 ∧
      u.getReg .x2 = s.getReg .x2 ∧ u.getReg .x7 = 1 ∧
      MemEqOutside [(scratch 0,scratch 0+8)] s u := by
  have sa := symRun_sound prepABlock h.prepA s hp (by simp only [prepABlock.res,Result.obligs,Oblig.all])
  let a := prepABlock.res.toState s
  have sb := symRun_sound prepBBlock h.prepB a rfl (by simp only [prepBBlock.res,Result.obligs,Oblig.all])
  let b := prepBBlock.res.toState a
  have b11 : b.getReg .x11 = W (scratch 0) := rfl
  have b7 : b.getReg .x7 = 1#64 := rfl
  have bm : ∀ q, b.getMem q = s.getMem q := fun _ => rfl
  have st := symRun_sound prepareBlock h.prepare b rfl (by
    simp only [prepareBlock.res,Result.obligs,Oblig.all,Oblig.holds,Addr.eval,E.eval,b11,BitVec.add_zero]
    decide)
  let u := prepareBlock.res.toState b
  refine ⟨u,(sa.trans sb).trans st,rfl,rfl,b11,?_,rfl,rfl,?_⟩
  · rw [show u = prepareBlock.res.st.toState b (prepareBlock.res.pc.eval b) from rfl,
        SymState.toState_getMem]
    rfl
  · have fb : MemEqOutside [(scratch 0,scratch 0+8)] b u := by
      change MemEqOutside _ b (prepareBlock.res.st.toState b (prepareBlock.res.pc.eval b))
      apply SymState.memEqOutside
      intro kv hk c hc
      simp only [prepareBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
      subst kv
      have out := hc _ (List.mem_cons_self ..)
      rintro e
      simp only [Addr.eval,E.eval,b11,BitVec.add_zero] at e
      subst e
      exact (by decide : ¬((W (scratch 0)).toNat < scratch 0 ∨
        scratch 0+8 ≤ (W (scratch 0)).toNat)) out
    exact fun x hx => (fb x hx).trans (bm x)

def Work (d e : Nat) (s t : MachineState) :=
  MemEqOutside [(scratch 1,scratch 11+3552),(d,e)] s t

theorem copy_prefix (h : Schedule im) (hp : s.pc = 0x1b98) (empty : Blank s)
    (ld : DataAt FoldStream.dst 0xff3c90 s) :
    ∃ t, Steps im s 9 9 t ∧ t.pc = 0x2ae4 ∧ t.getReg .x11 = W (scratch 0) ∧
      t.getReg .x9 = W 0xff4a40 ∧ (∀ w p, CellRow t w p 0) ∧
      Pad t ∧ (∀ m, 1 ≤ m → m ≤ 11 → Zero t m 0) ∧ DataAt FoldStream.dst 0xff3c90 t ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x7 = 1 ∧
      MemEqOutside [(scratch 0,scratch 0+8)] s t := by
  obtain ⟨t,st,tp,t9,t11,t0,t2,t7,tm⟩ := init_prefix h hp
  have zero : ∀ q, 0xfe05f0 ≤ q → q < 0xff3c90 →
      (q < scratch 0 ∨ scratch 0+8 ≤ q) → t.getMem (W q) = 0#64 := by
    intro q l v e
    rw [read_away tm (by unfold MEMORY_BYTES;omega) e,empty q l v]
  have dst : DataAt FoldStream.dst 0xff3c90 t := by
    apply DpBoot.keep_data ld _ (by rw [FoldStream.dst_len];decide)
    intro x hx _
    exact tm x (by simp [scratch];omega)
  refine ⟨t,st,tp,t11,t9,?_,?_,?_,dst,t2,t7,tm⟩
  · intro w p
    change CellRow t w p 0
    intro i hi
    rw [WDp.count,Nat.zero_sub]
    cases i with
    | zero => exact t0
    | succ i =>
      rw [zero _ (by unfold scratch;omega) (by unfold scratch;omega) (.inr (by omega))]
      rfl
  · intro k hk j hj l
    exact zero _ (by unfold scratch;omega) (by unfold scratch;omega) (by unfold scratch;omega)
  · intro m h1 h2 i _ hi
    exact zero _ (by unfold scratch;omega) (by unfold scratch;omega) (.inr (by unfold scratch;omega))


end ShrincsGolfCandidate.S2769.Machine.Vdp
