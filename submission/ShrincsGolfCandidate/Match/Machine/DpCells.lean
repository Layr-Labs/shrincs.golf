-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
import ShrincsGolfCandidate.Match.Machine.DpMoves
set_option debug.skipKernelTC true

/-! # Scratch rows and reconstruction of stored prefixes -/

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000


/-- The space below the literal array is still empty on entry. The NTT
initializer replaces every scratch byte once its last use is over. -/
def scratch (k : Nat) := 0xfe0800 + 4096*k
def Pad (s : MachineState) :=
  ∀ k ≤ 11, ∀ j, 1 ≤ j → j ≤ 54 → s.getMem (W (scratch k - 8*j)) = 0#64
def CellRow (s : MachineState) (w p k : Nat) :=
  ∀ i < 444, s.getMem (W (scratch k + 8*i)) = W (WDp.count w p k i)

def runVal (w p k : Nat) : Nat → Word
  | 0 => 0#64
  | i+1 => W (WDp.count w p (k+1) i)

theorem pad_write {s t : MachineState} {r : Nat} (h : Pad s)
    (fr : MemEqOutside [(scratch r,scratch r+3552)] s t) : Pad t := by
  intro k hk j lo hi
  rw [read_away fr (by unfold MEMORY_BYTES scratch;omega) (by unfold scratch;omega)]
  exact h k hk j lo hi

private theorem cancel_term {a b c d : Nat} (e : a+b=c+d) : W c + W d - W b = W a := by
  unfold W
  rw [bv_ofNat_add,← e,BitVec.ofNat_add,BitVec.add_sub_cancel]

theorem row_lag {s : MachineState} {w p k : Nat}
    (h : CellRow s w p k) (pad : Pad s) (hw : 1 < w) (lim : w ≤ 54)
    (hk : k < 11) (i : Nat) (hi : i < 444) :
    s.getMem (W (scratch k - 8*widthAt w p k + 8*i)) = W (dc w p k i (widthAt w p k)) := by
  have hb : widthAt w p k ≤ 54 := by unfold widthAt;split <;> omega
  have hs : 8*widthAt w p k ≤ scratch k := by unfold scratch;omega
  unfold dc
  split
  · rw [show scratch k - 8*widthAt w p k + 8*i = scratch k + 8*(i-widthAt w p k) by omega]
    exact h _ (by omega)
  · rw [show scratch k - 8*widthAt w p k + 8*i = scratch k - 8*(widthAt w p k-i) by omega]
    exact pad k (by omega) _ (by omega) (by omega)

theorem window {s : MachineState} {w p k : Nat}
    (h : CellRow s w p k) (pad : Pad s) (hw : 1 < w) (lim : w ≤ 54) (hk : k < 11)
    (i : Nat) (hi : i < 444) :
    saved s (scratch k + 8*i) (scratch k - 8*widthAt w p k + 8*i) (runVal w p k i) =
      runVal w p k (i+1) := by
  rw [saved,h _ hi,row_lag h pad hw lim hk i hi]
  cases i with
  | zero =>
    have pos : 0 < widthAt w p k := by unfold widthAt;split <;> omega
    rw [runVal,runVal,dc,if_neg (by omega),count_zero w p k hw,BitVec.zero_add]
    exact BitVec.sub_zero _
  | succ i => exact cancel_term (count_step w p k i)

theorem build_row {im : Image} {pc : Word} {s : MachineState} {w p k : Nat}
    (hc : CodeAt im pc scanCode) (hp : s.pc = pc)
    (start : ScanRegs s (scratch k) (scratch k - 8*widthAt w p k) (scratch (k+1)) 444 0)
    (h : CellRow s w p k) (pad : Pad s) (hw : 1 < w) (lim : w ≤ 54) (hk : k < 11) :
    ∃ t, Steps im s 4440 4440 t ∧ t.pc = pc + 40#64 ∧ RegsPreserved scanUsed s t ∧
      CellRow t w p (k+1) ∧ MemEqOutside [(scratch (k+1),scratch (k+1)+3552)] s t := by
  have hb : widthAt w p k ≤ 54 := by unfold widthAt;split <;> omega
  obtain ⟨t,st,pt,rt,_,_,wt,mt⟩ :=
    scan_run hc 444 (v:=runVal w p k) (s:=s) hp start (by unfold scratch;omega)
      (by unfold scratch;omega) (by unfold scratch;omega)
      (by unfold scratch MEMORY_BYTES;omega) (by unfold scratch MEMORY_BYTES;omega)
      (by unfold scratch MEMORY_BYTES;omega)
      (by unfold Apart scratch;omega) (by unfold Apart scratch;omega)
      (window h pad hw lim hk)
  exact ⟨t,st,pt,rt,wt,mt⟩

def last (w p k : Nat) := (dpRows (widths w p k)).getLastD []
def segment (w p k : Nat) := wordsLE ((last w p k).take (dpSpan w p k))

theorem segment_length {w : Nat} (hw : 1 < w) (p k : Nat) :
    (segment w p k).length = 8*dpSpan w p k := by
  rw [segment,wordsLE_length,List.length_take,last,(last_row hw p k).1,
    min_eq_left (show dpSpan w p k ≤ 444 from min_le_left ..),Nat.mul_comm]

theorem data_words {s : MachineState} (r : List Nat) (a : Nat)
    (h : ∀ i, (hi : i < r.length) → s.getMem (W (a+8*i)) = W r[i]) :
    DataAt (wordsLE r) a s := by
  induction r generalizing a with
  | nil => intro i hi; change 8*i < 0 at hi; omega
  | cons n ns ih =>
    have x : DataAt (bytesLE n 8) a s := by
      intro i hi
      have e : i=0 := by simp [bytesLE] at hi;omega
      subst i
      rw [List.drop_zero,List.take_of_length_le (by simp [bytesLE]),read_word]
      exact h 0 (by simp)
    have y : DataAt (wordsLE ns) (a+8) s := by
      apply ih
      intro i hi
      rw [show a+8+8*i=a+8*(i+1) by omega]
      exact h (i+1) (by simpa)
    exact joinData x y (by simp [bytesLE]) (by simp [bytesLE])

theorem emit_segment {s : MachineState} {w p k a : Nat} (hw : 1 < w)
    (h : ∀ i < dpSpan w p k, s.getMem (W (a+8*i)) = W (WDp.count w p k i)) :
    DataAt (segment w p k) a s := by
  unfold segment
  apply data_words
  intro i hi
  rw [List.length_take] at hi
  rw [List.getElem_take]
  exact (h i (by omega)).trans (congrArg W ((last_row hw p k).2 i (by exact (Nat.lt_min.mp hi).2)).symm)

end ShrincsGolfCandidate.S2769.Machine.DpBoot
