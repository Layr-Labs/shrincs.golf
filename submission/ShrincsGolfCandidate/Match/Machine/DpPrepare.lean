-- Modified 2026-12-16 (Yukon, link Q4 = our P7 ported): packer emit64 helper moved into the dead hole at 0x2440; base Yukon link Q3 on Sikloon-btc PR 991 (b9c953c8), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link Q3 = our P6 ported): packer muladd helper moved into the route-code nop hole at 0x651c, idea from zereraz submission 8ff7dc82; base Yukon link Q2 on Sikloon-btc PR 991 (b9c953c8), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link Q2 = our P5 ported): two sign boot routines moved into unreachable holes; base Yukon link Q1 on Sikloon-btc PR 991 (b9c953c8), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link Q1 = our P1 ported): never-executed sign nops filled with relocated code; base Sikloon-btc PR 991 (b9c953c8), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Restore 1050 table words through the aligned byte-index window.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 (Yukon, two unpack passes): the 1050 table words arrive unpacked, so the prefix step only sets the cursor and the constant scratch row.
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

/-- The 1050 table words are already unpacked. Initialize the
constant row in memory below them and the cursor after them. -/
theorem init_prefix (h : Schedule im) (hp : s.pc = 0x8344) :
    ∃ u, Steps im s 6 6 u ∧ u.pc = 0x835c ∧
      u.getReg .x9 = W 0xff4a40 ∧ u.getReg .x11 = W (scratch 0) ∧
      u.getMem (W (scratch 0)) = 1#64 ∧
      MemEqOutside [(scratch 0,scratch 0+8)] s u := by
  have hc : CodeAt im 0x8344 contCode := CodeAt.sub h.prepare 3 6 (by decide)
  have st := symRun_sound prepareBlock hc s hp (by simp only [prepareBlock.res,Result.obligs,Oblig.all])
  let u := prepareBlock.res.toState s
  refine ⟨u,st,rfl,rfl,rfl,?_,?_⟩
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

theorem copy_prefix (h : Schedule im) (hp : s.pc = 0x8344)
    (empty : Blank s) (ld : DataAt SigWindow.dst 0xff2970 s) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = 0x835c ∧ t.getReg .x11 = W (scratch 0) ∧
      t.getReg .x9 = W 0xff4a40 ∧ (∀ w p, CellRow t w p 0) ∧
      Pad t ∧ DataAt SigWindow.dst 0xff2970 t ∧
      MemEqOutside [(scratch 0,scratch 0+8),(0xff2970,0xff4a40)] s t := by
  obtain ⟨t,su,tp,td,tr,u0,um⟩ := init_prefix h hp
  have pref : DataAt SigWindow.dst 0xff2970 t := by
    apply keep_data ld _ (by rw [SigWindow.dst_len];decide)
    intro x hx _
    exact um x (by simp [scratch];omega)
  have zero : ∀ q, 0xfe05f0 ≤ q → q < 0xff2970 →
      (q < scratch 0 ∨ scratch 0+8 ≤ q) → t.getMem (W q) = 0#64 := by
    intro q l v e
    rw [read_away um (by unfold MEMORY_BYTES;omega) e,empty q l v]
  refine ⟨_,su,tp,
    tr,td,?_,?_,pref,?_⟩
  · intro w p
    intro i hi
    rw [WDp.count,Nat.zero_sub]
    cases i with
    | zero => exact u0
    | succ i =>
      rw [zero _ (by unfold scratch;omega) (by unfold scratch;omega) (.inr (by omega))]
      rfl
  · intro k hk j hj l
    exact zero _ (by unfold scratch;omega) (by unfold scratch;omega) (by unfold scratch;omega)
  · intro x hx
    simp only [List.forall_mem_cons] at hx
    exact um x (by simpa using hx.1)

end ShrincsGolfCandidate.S2769.Machine.DpBoot
