-- Modified 2026-12-19 (Yukon, merge M10: RKursatV's verifier from PR 1042 (0ba8e4cd) on prasincs's PR 1043 (858159ac)): this file is the PR 1042 version, for RKursatV's verifier (2,224 code words + 736 data bytes = 9,632 bytes); it replaces the PR 1043 version together with its header lines.
-- Modified 2026-12-19 (Yukon, verify T2): the prepare words run after the fold table generator (from 0x1d14, 5 steps); no fold-stream pass.
-- Modified 2026-12-19 (Yukon, verify V2): the fold returns to 0x21fc.
-- Modified 2026-12-19 (Yukon, verify V1): `copy_prefix` also returns that scratch rows 1..11 are zero; the fold returns to 0x30e8.
-- Modified 2026-12-18 (Yukon, merge M8: RKursatV's verifier from PR 1029 (b9562a43)): this file is RKursatV's PR 1029 version (verify foldhole, tramp and psplit); verifier 2,371 code words + 960 data bytes = 10,444 bytes.
-- Modified 2026-12-18 (Yukon, verify psplit): the prepare block starts at 0x1c80 and takes 11 steps (two jumps more).
-- Modified 2026-12-18 (Yukon, verify foldhole): the fold body is at 0x20e4.
-- Modified 2026-12-18 (Yukon, P6 = Y6 on PR 1016: verifier info rows as a byte stream): verifier pcs behind the tail unpacker moved up 8 bytes; the fold body is at 0x3414; the verifier stores the 72 info rows as header nibbles and big-endian bytes (cut C5): disk 960 bytes at 0xfffc40, verifier 10,528 bytes.
-- Modified 2026-12-18 (Yukon, P3 = Y3 on PR 1016: verifier rounds generator): verifier pcs behind the tail unpacker moved up 40 bytes; the fold body is at 0x340c; the verifier stores round rows 0, 1, 2 and 14 and generates rows 3..13 at start-up (cut C3): disk 1,440 bytes at 0xfffa60, verifier 10,912 bytes.
-- Modified 2026-12-18 (Yukon, P2 = Y2 on PR 1016: verifier info rows copy): verifier pcs behind the tail unpacker moved up 64 bytes; the fold body is at 0x33e4; the verifier stores info rows 0..31 and 48..71 and copies rows 32..47 from rows 0..15 at start-up (cut C4): disk 1,520 bytes at 0xfffa10, verifier 10,952 bytes.
-- Modified 2026-12-18 (Yukon, P1 = Y1 on PR 1016: verifier divisor fill): verifier pcs behind the tail unpacker moved up 36 bytes (dictionary loop 40); the fold body is at 0x33a4; the verifier stores divisors 0..9, 41, 42 and fills the 32 equal cells 9..40 at start-up (cut C2): disk 1,648 bytes at 0xfff990, verifier 11,016 bytes.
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

/-- Yukon T2: after the fold table generator, the prepare words set the scratch pointer and the
first cell of the constant row, then fall into the width-43 seed at 0x21fc. -/
theorem init_prefix (h : Schedule im) (hp : s.pc = 0x1d14) :
    ∃ u, Steps im s 5 5 u ∧ u.pc = 0x21fc ∧ u.getReg .x9 = s.getReg .x9 ∧
      u.getReg .x11 = W (scratch 0) ∧ u.getMem (W (scratch 0)) = 1#64 ∧
      MemEqOutside [(scratch 0,scratch 0+8)] s u := by
  have sb := symRun_sound prepareBBlock h.prepB s hp (by simp only [prepareBBlock.res,Result.obligs,Oblig.all])
  let b := prepareBBlock.res.toState s
  have b11 : b.getReg .x11 = W (scratch 0) := by
    simp only [b,Result.toState_getReg,SymState.toState_getReg,prepareBBlock.res,
      RegFile.get,E.eval,BinOp.eval]
    rfl
  have st := symRun_sound prepareBlock h.prepare b rfl (by
    simp only [prepareBlock.res,Result.obligs,Oblig.all,Oblig.holds,Addr.eval,E.eval,b11]
    decide)
  let u := prepareBlock.res.toState b
  have bm : ∀ x, b.getMem x = s.getMem x := fun _ => rfl
  refine ⟨u,sb.trans st,rfl,rfl,b11,?_,?_⟩
  · rw [show u = prepareBlock.res.st.toState b (prepareBlock.res.pc.eval b) from rfl,
        SymState.toState_getMem]
    rfl
  · have tail : MemEqOutside [(scratch 0,scratch 0+8)] b u := by
      change MemEqOutside _ b (prepareBlock.res.st.toState b (prepareBlock.res.pc.eval b))
      apply SymState.memEqOutside
      intro kv hk c hc
      simp only [prepareBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
      subst kv
      have out := hc _ (List.mem_cons_self ..)
      rintro rfl
      exact (by decide : ¬((W (scratch 0)).toNat < scratch 0 ∨
        scratch 0+8 ≤ (W (scratch 0)).toNat)) out
    intro x hx
    exact (tail x hx).trans (bm x)

def Work (d e : Nat) (s t : MachineState) :=
  MemEqOutside [(scratch 1,scratch 11+3552),(d,e)] s t

theorem copy_prefix (h : Schedule im) (hp : s.pc = 0x1d14)
    (r9 : s.getReg .x9 = W 0xff4a40) (empty : Blank s)
    (ld : DataAt FoldStream.dst 0xff3c90 s) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = 0x21fc ∧ t.getReg .x11 = W (scratch 0) ∧
      t.getReg .x9 = W 0xff4a40 ∧ (∀ w p, CellRow t w p 0) ∧
      Pad t ∧ (∀ j, 0 < j → j ≤ 11 → ∀ i < 444, t.getMem (W (scratch j + 8*i)) = 0#64) ∧
      DataAt FoldStream.dst 0xff3c90 t ∧
      MemEqOutside [(scratch 0,scratch 0+8),(0xff3c90,0xff4a40)] s t := by
  obtain ⟨t,st,tp,t9,tr,t0,tm⟩ := init_prefix h hp
  have zero : ∀ q, 0xfe05f0 ≤ q → q < 0xff3c90 →
      (q < scratch 0 ∨ scratch 0+8 ≤ q) → t.getMem (W q) = 0#64 := by
    intro q l v e
    rw [read_away tm (by unfold MEMORY_BYTES;omega) e,empty q l v]
  have keep : DataAt FoldStream.dst 0xff3c90 t := by
    apply DpBoot.keep_data ld _ (by rw [FoldStream.dst_len];decide)
    intro x hx _
    exact tm x (by simp [scratch];omega)
  refine ⟨t,st,tp,tr,t9.trans r9,?_,?_,?_,keep,?_⟩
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
  · intro j h1 h2 i hi
    exact zero _ (by unfold scratch;omega) (by unfold scratch;omega) (.inr (by unfold scratch;omega))
  · intro x hx
    simp only [List.forall_mem_cons] at hx
    exact tm x (by simpa using hx.1)


end ShrincsGolfCandidate.S2769.Machine.Vdp
