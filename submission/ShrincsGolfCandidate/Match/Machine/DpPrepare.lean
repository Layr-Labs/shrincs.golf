-- Modified 2026-12-17 (Yukon, quad routine for the digits 7..10): the signer packer is 12 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, quad routine shared with the chain loop): the signer packer is 22 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, packed path quads): the signer packer is 84 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, helper moves on PR 993): muladd and emit_var leave the packer for the never-executed padding at 0x651c and 0x1e94, as in PR 989; the packer is 25 words shorter.
-- Modified 2026-12-17 (Yukon, hole fill on PR 993): carry, reread and fOpen move into never-executed padding (0x61d4, 0x6694, 0x1c48) as in the hole-fill layout of PR 989; the signer tail is 96 words shorter.
-- Modified 2026-12-17 (Yukon, chunk join): the signer header is 80 words shorter; the packer address, lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, shared route tails): the signer packer is 96 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- PiHiker, 2026-12-16. Share the signer conversion loop and fit two startup routines in the released slots.
-- PiHiker, 2026-12-16. Pack the route operands into a single LUI and share the decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Restore 1050 table words through the aligned byte-index window.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
import ShrincsGolfCandidate.Match.Machine.DpSchedule

/-! # Initialize scratch, copy 4896 bytes and expand the fold dictionary -/

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000


variable {im : Image} {s t : MachineState}

def Blank (s : MachineState) :=
  ∀ q, 0xfe05f0 ≤ q → q < 0xff2970 → s.getMem (W q) = 0#64

/-- The entry has only the shortened suffix in memory. Initialize the
constant row in memory below it, before relocating the prefix. -/
theorem init_prefix (h : Schedule im) (hp : s.pc = 0x7878) (r : s.getReg .x2 = W 0xffe540) :
    ∃ u, Steps im s 9 9 u ∧ u.pc = 0x7adc ∧ u.getReg .x8 = W 0xffe540 ∧
      u.getReg .x9 = W 0xff2970 ∧ u.getReg .x10 = W (0xffe540+1050) ∧ u.getReg .x11 = W (scratch 0) ∧
      u.getMem (W (scratch 0)) = 1#64 ∧
      MemEqOutside [(scratch 0,scratch 0+8)] s u := by
  have st := symRun_sound prepareBlock h.prepare s hp (by simp only [prepareBlock.res,Result.obligs,Oblig.all])
  let u := prepareBlock.res.toState s
  refine ⟨u,st,rfl,r,rfl,?_,rfl,?_,?_⟩
  · change s.getReg .x2 + 1050#64 = _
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

theorem copy_prefix (h : Schedule im) (hp : s.pc = 0x7878)
    (r : s.getReg .x2 = W 0xffe540) (empty : Blank s)
    (ld : DataAt SigWindow.src 0xffe540 s) :
    ∃ t, Steps im s 9460 9460 t ∧ t.pc = 0x789c ∧ t.getReg .x11 = W (scratch 0) ∧
      t.getReg .x9 = W 0xff4a40 ∧ (∀ w p, CellRow t w p 0) ∧
      Pad t ∧ DataAt SigWindow.dst 0xff2970 t ∧
      MemEqOutside [(scratch 0,scratch 0+8),(0xff2970,0xff4a40)] s t := by
  obtain ⟨u,su,up,ua,ud,un,ur,u0,um⟩ := init_prefix h hp r
  have data : DataAt SigWindow.src SigWindow.tape u := by
    apply keep_data ld _ (by rw [SigWindow.src_len];decide)
    intro x hx _
    exact um x (by simp [scratch];omega)
  obtain ⟨t,ut,tp,td,tr,pref,tm⟩ := SigWindow.run h.stream up ua ud un data
  have endStep := symRun_sound finishBlock h.finish t tp trivial
  change MemEqOutside [(0xff2970,0xff4a40)] u t at tm
  have zero : ∀ q, 0xfe05f0 ≤ q → q < 0xff2970 →
      (q < scratch 0 ∨ scratch 0+8 ≤ q) → t.getMem (W q) = 0#64 := by
    intro q l v e
    rw [read_away tm (by unfold MEMORY_BYTES;omega) (.inl v),
        read_away um (by unfold MEMORY_BYTES;omega) e,empty q l v]
  refine ⟨_,(su.trans ut).trans endStep,rfl,
    tr.trans ur,td,?_,?_,pref,?_⟩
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

end ShrincsGolfCandidate.S2769.Machine.DpBoot
