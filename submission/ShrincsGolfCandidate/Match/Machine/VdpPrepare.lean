-- Modified 2026-12-22 (Yukon, P6e / Cut 1: prepare block falls into `seedACode` at 0x2b28 with `x7 = 1`; idea: public notes 43b83921, 14bfdedf)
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

theorem init_prefix (h : Schedule im) (hp : s.pc = 0x1bd4) :
    ∃ u, Steps im s 9 9 u ∧ u.pc = 0x2b28 ∧
      u.getReg .x9 = W 0xff4a40 ∧ u.getReg .x11 = W (scratch 0) ∧
      u.getReg .x7 = 1#64 ∧ u.getMem (W (scratch 0)) = 1#64 ∧
      MemEqOutside [(scratch 0, scratch 0 + 8)] s u := by
  have sa := symRun_sound prepABlock h.prepA s hp (by simp only [prepABlock.res, Result.obligs, Oblig.all])
  let a := prepABlock.res.toState s
  have sb := symRun_sound prepBBlock h.prepB a rfl (by simp only [prepBBlock.res, Result.obligs, Oblig.all])
  let b := prepBBlock.res.toState a
  have b11 : b.getReg .x11 = W (scratch 0) := rfl
  have b7 : b.getReg .x7 = 1#64 := rfl
  have bm : ∀ q, b.getMem q = s.getMem q := fun _ => rfl
  have st := symRun_sound prepareBlock h.prepare b rfl (by
    simp only [prepareBlock.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, b11, BitVec.add_zero]
    decide)
  let u := prepareBlock.res.toState b
  refine ⟨u, (sa.trans sb).trans st, rfl, rfl, b11, b7, ?_, ?_⟩
  · rw [show u = prepareBlock.res.st.toState b (prepareBlock.res.pc.eval b) from rfl,
        SymState.toState_getMem]
    rfl
  · have fb : MemEqOutside [(scratch 0, scratch 0 + 8)] b u := by
      change MemEqOutside _ b (prepareBlock.res.st.toState b (prepareBlock.res.pc.eval b))
      apply SymState.memEqOutside
      intro kv hk c hc
      simp only [prepareBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
      subst kv
      have out := hc _ (List.mem_cons_self ..)
      rintro e
      simp only [Addr.eval, E.eval, b11, BitVec.add_zero] at e
      subst e
      exact (by decide : ¬((W (scratch 0)).toNat < scratch 0 ∨
        scratch 0 + 8 ≤ (W (scratch 0)).toNat)) out
    exact fun x hx => (fb x hx).trans (bm x)

def Work (d e : Nat) (s t : MachineState) :=
  MemEqOutside [(scratch 1, scratch 11 + 3552), (d, e)] s t

theorem copy_prefix (h : Schedule im) (hp : s.pc = 0x1bd4) (empty : Blank s)
    (ld : DataAt FoldStream.dst 0xff3c90 s) :
    ∃ t, Steps im s 9 9 t ∧ t.pc = 0x2b28 ∧ t.getReg .x11 = W (scratch 0) ∧
      t.getReg .x9 = W 0xff4a40 ∧ t.getReg .x7 = 1#64 ∧ (∀ w p, CellRow t w p 0) ∧
      Pad t ∧ (∀ m, 1 ≤ m → m ≤ 11 → Zero t m 0) ∧ DataAt FoldStream.dst 0xff3c90 t ∧
      MemEqOutside [(scratch 0, scratch 0 + 8)] s t := by
  obtain ⟨t, st, tp, t9, t11, t7, t0, tm⟩ := init_prefix h hp
  have zero : ∀ q, 0xfe05f0 ≤ q → q < 0xff3c90 →
      (q < scratch 0 ∨ scratch 0 + 8 ≤ q) → t.getMem (W q) = 0#64 := by
    intro q l v e
    rw [read_away tm (by unfold MEMORY_BYTES; omega) e, empty q l v]
  have dst : DataAt FoldStream.dst 0xff3c90 t := by
    apply DpBoot.keep_data ld _ (by rw [FoldStream.dst_len]; decide)
    intro x hx _
    exact tm x (by simp [scratch]; omega)
  refine ⟨t, st, tp, t11, t9, t7, ?_, ?_, ?_, dst, tm⟩
  · intro w p i hi
    rw [WDp.count, Nat.zero_sub]
    cases i with
    | zero => exact t0
    | succ i =>
      rw [zero _ (by unfold scratch; omega) (by unfold scratch; omega) (.inr (by omega))]
      rfl
  · intro k hk j hj l
    exact zero _ (by unfold scratch; omega) (by unfold scratch; omega) (by unfold scratch; omega)
  · intro m h1 h2 i _ hi
    exact zero _ (by unfold scratch; omega) (by unfold scratch; omega) (.inr (by unfold scratch; omega))

end ShrincsGolfCandidate.S2769.Machine.Vdp
