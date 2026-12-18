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

/-- The entry has only the shortened suffix in memory. Initialize the
constant row in memory below it, before relocating the prefix. -/
theorem init_prefix (h : Schedule im) (hp : s.pc = 0x30d8) (r : s.getReg .x2 = W 0xfff630) :
    ∃ u, Steps im s 9 9 u ∧ u.pc = 0x3380 ∧ u.getReg .x8 = W 0xfff630 ∧
      u.getReg .x9 = W 0xff3c90 ∧ u.getReg .x10 = W (0xfff630+438) ∧ u.getReg .x11 = W (scratch 0) ∧
      u.getReg .x1 = 0x30fc ∧ u.getMem (W (scratch 0)) = 1#64 ∧
      MemEqOutside [(scratch 0,scratch 0+8)] s u := by
  have st := symRun_sound prepareBlock h.prepare s hp (by simp only [prepareBlock.res,Result.obligs,Oblig.all])
  let u := prepareBlock.res.toState s
  refine ⟨u,st,rfl,r,rfl,?_,rfl,rfl,?_,?_⟩
  · change s.getReg .x2 + 438#64 = _
    rw [r]
    rfl
  · rw [show u = prepareBlock.res.st.toState s (prepareBlock.res.pc.eval s) from rfl,
        SymState.toState_getMem]
    rfl
  · change MemEqOutside _ s (prepareBlock.res.st.toState s (prepareBlock.res.pc.eval s))
    apply SymState.memEqOutside
    intro kv hk b hb
    simp only [prepareBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    subst kv
    have out := hb _ (List.mem_cons_self ..)
    rintro rfl
    exact (by decide : ¬((W (scratch 0)).toNat < scratch 0 ∨
      scratch 0+8 ≤ (W (scratch 0)).toNat)) out

def Work (d e : Nat) (s t : MachineState) :=
  MemEqOutside [(scratch 1,scratch 11+3552),(d,e)] s t

theorem copy_prefix (h : Schedule im) (hp : s.pc = 0x30d8)
    (r : s.getReg .x2 = W 0xfff630) (empty : Blank s)
    (ld : DataAt FoldStream.src 0xfff630 s) :
    ∃ t, Steps im s 3514 3514 t ∧ t.pc = 0x30fc ∧ t.getReg .x11 = W (scratch 0) ∧
      t.getReg .x9 = W 0xff4a40 ∧ (∀ w p, CellRow t w p 0) ∧
      Pad t ∧ DataAt FoldStream.dst 0xff3c90 t ∧
      MemEqOutside [(scratch 0,scratch 0+8),(0xff3c90,0xff4a40)] s t := by
  obtain ⟨u,su,up,ua,ud,un,ur,_,u0,um⟩ := init_prefix h hp r
  have disk : DataAt FoldStream.src FoldStream.tape u := by
    apply DpBoot.keep_data ld _ (by rw [FoldStream.src_len];decide)
    intro x hx _
    exact um x (by simp [scratch];omega)
  obtain ⟨t,ut,tp,td,tr,tc,tm⟩ := FoldStream.run h.folds up ua ud un disk
  have done := symRun_sound foldExitBlock h.exitFold t tp trivial
  have zero : ∀ q, 0xfe05f0 ≤ q → q < 0xff3c90 →
      (q < scratch 0 ∨ scratch 0+8 ≤ q) → t.getMem (W q) = 0#64 := by
    intro q l v e
    rw [read_away tm (by unfold MEMORY_BYTES;omega) (.inl v),
        read_away um (by unfold MEMORY_BYTES;omega) e,empty q l v]
  refine ⟨_,(su.trans ut).trans done,rfl,tr.trans ur,td,?_,?_,tc,?_⟩
  · intro w p
    change CellRow t w p 0
    intro i hi
    rw [WDp.count,Nat.zero_sub]
    cases i with
    | zero => exact (read_away tm (by decide) (by decide)).trans u0
    | succ i =>
      rw [zero _ (by unfold scratch;omega) (by unfold scratch;omega) (.inr (by omega))]
      rfl
  · intro k hk j hj l
    exact zero _ (by unfold scratch;omega) (by unfold scratch;omega) (by unfold scratch;omega)
  · intro x hx
    simp only [List.forall_mem_cons] at hx
    exact (tm x (by simpa using hx.2.1)).trans (um x (by simpa using hx.1))


end ShrincsGolfCandidate.S2769.Machine.Vdp
