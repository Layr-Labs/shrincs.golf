-- Modified 2026-12-16 (Yukon, link P7): packer emit64 helper moved into the dead hole at 0x2440 (continues the hole fills of links P1/P5); base Yukon link P6 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P6): packer muladd helper moved into the route-code nop hole at 0x651c, idea from zereraz submission 8ff7dc82; base Yukon link P5 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P5): two sign boot routines moved into unreachable holes; base Yukon link P4 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P4): constant-step loop for the width-43 row table; base Yukon link P3 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P2): boot row calls of the signer tables run as two counted loops; base Yukon link P1 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P1): never-executed sign nops filled with relocated code; base PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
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
theorem init_prefix (h : Schedule im) (hp : s.pc = 0x8338) (r : s.getReg .x2 = W 0xffe540) :
    ∃ u, Steps im s 9 9 u ∧ u.pc = 0x84f4 ∧ u.getReg .x8 = W 0xffe540 ∧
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

theorem copy_prefix (h : Schedule im) (hp : s.pc = 0x8338)
    (r : s.getReg .x2 = W 0xffe540) (empty : Blank s)
    (ld : DataAt SigWindow.src 0xffe540 s) :
    ∃ t, Steps im s 9460 9460 t ∧ t.pc = 0x835c ∧ t.getReg .x11 = W (scratch 0) ∧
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
