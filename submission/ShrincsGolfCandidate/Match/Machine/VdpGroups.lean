-- Modified 2026-12-22 (Yukon, P6e / Cut 1: `Work` helpers for paired-row DP table builder; idea: public notes 43b83921, 14bfdedf)
import ShrincsGolfCandidate.Match.Machine.VdpPrepare

namespace ShrincsGolfCandidate.S2769.Machine.Vdp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (saved ScanRegs Apart read_away Pad CellRow scratch window runVal pad_write
  segment emit_segment spanBounds segment_length last)

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

variable {im : Image} {s u t : MachineState} {d e f w p : Nat}

theorem Work.keep (a : Work d e s t) {xs : List Byte} {b : Nat} (h : DataAt xs b s)
    (lo : 0xff2970 ≤ b) (hi : b + xs.length ≤ d) (lim : d ≤ MEMORY_BYTES) : DataAt xs b t := by
  apply keep_data h _ (by omega)
  intro x hx hy
  exact a x (by simp [scratch]; omega)

theorem Work.base (a : Work d e s t) (h : CellRow s w p 0)
    (lo : 0xff2970 ≤ d) : CellRow t w p 0 := by
  intro i hi
  have x : (W (scratch 0 + 8 * i)).toNat = scratch 0 + 8 * i :=
    bv_ofNat_toNat_of_lt (by unfold scratch; omega)
  exact (a _ (by simp only [List.forall_mem_cons, x]; exact
      ⟨.inl (by unfold scratch; omega), .inl (by unfold scratch; omega), by simp⟩)).trans (h i hi)

theorem Work.link (a : Work d e s u) (b : Work e f u t) (de : d ≤ e) (ef : e ≤ f) : Work d f s t := by
  intro x hx
  simp at hx
  exact (b x (by simp; omega)).trans (a x (by simp; omega))

theorem Work.initial (a : Work (d + 8) e u t) (b : MemEqOutside [(d, d + 8)] s u) (de : d + 8 ≤ e) :
    Work d e s t := by
  intro x hx
  simp at hx
  exact (a x (by simp; omega)).trans (b x (by simp; omega))

theorem wp_zero (w p : Nat) : dpSpan w p 0 = 1 := by simp [dpSpan, dpDegree]

theorem block0 (w p : Nat) :
    dpPack w p (widths w p 11) = segment w p 0 ++ chunks w p 0 11 := by
  have a := chunks_pack w p 0 11
  rw [a]
  congr 1
  simp only [DpBoot.segment, DpBoot.last, widths, Nat.zero_sub, Nat.zero_min, List.replicate_zero, List.nil_append]
  rfl

theorem seed_write (s : MachineState) {d : Nat} (_hd : d % 8 = 0) (_dl : 0xff4a40 ≤ d)
    (_du : d + 8 ≤ 0xffcf70) {w p : Nat} (hw : 1 < w) (h1 : s.getMem (W d) = 1#64) :
    DataAt (segment w p 0) d s := by
  apply emit_segment hw
  intro i hi
  rw [wp_zero] at hi
  obtain rfl : i = 0 := by omega
  simp only [Nat.mul_zero, Nat.add_zero, WDp.count, Nat.zero_sub, cntCut, ShrincsGolfCandidate.S2795.cntW, ↓reduceIte]
  exact h1

end ShrincsGolfCandidate.S2769.Machine.Vdp
