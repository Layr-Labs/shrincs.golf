-- Modified 2026-12-21 (Yukon, P4b / S-FOLD-BANK + S-PREP-C1-ADD: shared Compact.bank walk loops and RvsPrepare bRLBody calling CODE_hout_node_c1; ownerCode tail relocated into freed holes; ours): `loopS` adds +2 cyc/step (`3 * top c`) and `putCostW` adds +1 cyc/put (`putCost l i + i`).
-- Modified 2026-12-19 (Yukon, S-Wa: the signer's plain and absorbing walks merged behind one gate word; ours, after the key generator's v7)
-- Modified 2026-12-19 (Yukon, S-La: the signer's leaf chain calls rolled into one loop; ours)
-- Modified 2026-12-16 by PiHiker. Use the same list of chain calls with or without recording.
import ShrincsGolfCandidate.Match.Machine.FoldStart

/-! # One chain loop serves all four layers

Shared frame lemmas and the costs of the loop passes (Yukon S-La); the runs are in `FoldLoopS`.
-/
namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Survive.Fold91
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers


namespace Trace.Compact

open SFit (activeBase activeCount bitmap cacheEnd points)
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
variable {image : Image} {base : Word} {l : Fin 4} {c tree lf src dst i j n : Nat}
    {s t u : MachineState} {x : S54F.Sends} {v : S54F.Table}

theorem return_step (link : CodeAt image base ret) (h : s.pc = base) :
    Steps image s 1 1 (s.setPC (s.getReg .x4 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x4 0#12)) :=
    (CodeAt.fetch_at link 0 0x00020067#32 rfl s (by simpa using h)).trans rfl
  have hs : ordinaryStep s (.base (.JALR .x0 .x4 0#12)) =
      some (s.setPC (s.getReg .x4 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

abbrev clob : List Reg := .x4 :: Trace.clob

structure Move (l : Fin 4) (dst i j : Nat) (s t : MachineState) : Prop where
  regs : RegsPreserved clob s t
  mem : MemEqOutside (frame l dst) s t
  cursor : Cursor l j t
  keep : ∀ a < i, ∀ y, Point l i a s y → Point l j a t y
  le : i ≤ j

theorem Move.trans (a : Move l dst i j s t) (b : Move l dst j n t u) : Move l dst i n s u :=
  ⟨a.regs.trans b.regs (fun _ z => z) (fun _ z => z),a.mem.trans b.mem,b.cursor,
    fun k hk y h => b.keep k (hk.trans_le a.le) y (a.keep k hk y h),a.le.trans b.le⟩


private theorem weaken (h : Trace.Move l dst i j s t) : Move l dst i j s t :=
  ⟨h.regs.mono (by decide),h.mem,h.cursor,h.keep,h.le⟩


theorem linkedGen {tab : Nat} (a : Word) (g : GenAtBase tab l tree lf src dst x c v s) :
    GenAtBase tab l tree lf src dst x c v (s.setReg .x4 a) :=
  ⟨g.inputs,⟨g.bufs.ro,g.bufs.treeWord,g.bufs.zeros,fun j hj =>
    let p := g.bufs.pairs j hj
    ⟨p.treeWord,p.fst,p.snd,p.bits⟩⟩,g.zeros,g.outs,
    g.x5,g.x9,g.x11,g.x12,g.x21,g.x22,g.x23,g.x24,g.x25,g.x26,g.x27⟩

theorem linkedMode (s : MachineState) (a : Word) : RegsPreserved [.x4] s (s.setReg .x4 a) := by
  intro r h
  have hn : r ≠ .x4 := by intro e; subst r; exact h (by decide)
  simp [MachineState.getReg,MachineState.setReg,hn]

theorem linkedMove (a : Word) (cur : Cursor l i s) : Move l dst i i s (s.setReg .x4 a) := by
  refine ⟨(linkedMode s a).mono (by decide),fun _ _ => rfl,?_,?_,le_rfl⟩
  · simpa [Cursor,MachineState.getReg,MachineState.getMem,MachineState.setReg] using cur
  · intro j hj y p
    simpa [Point,acc,lowAt,NodeAt,MachineState.getReg,MachineState.getMem,MachineState.setReg] using p
theorem leave_gen {tab : Nat} (a : Word) (g : GenAtBase tab l tree lf src dst x c v s) :
    GenAtBase tab l tree lf src dst x c v (s.setPC a) :=
  ⟨g.inputs,⟨g.bufs.ro,g.bufs.treeWord,g.bufs.zeros,fun j hj =>
    let p := g.bufs.pairs j hj
    ⟨p.treeWord,p.fst,p.snd,p.bits⟩⟩,g.zeros,g.outs,
    g.x5,g.x9,g.x11,g.x12,g.x21,g.x22,g.x23,g.x24,g.x25,g.x26,g.x27⟩

/-! Yukon S-La: steps of one pass of the chain loop outside the walk. `headS`: from the loop head to the
walk entry (the `jalr x4` and the dispatch jump included); then the walk's return, the plain walks' `jal`
to the common return point, and `tailS`: the chain index read back, the slot or root stores and the
branch back. Each `mul` costs three more cycles than steps. Yukon S-Wa: a plain chain sets `x17 = 0` before the
`jalr x4` (one step) and its walk returns straight to the tail (one `jal` fewer), so a pass still costs
`headS + 1 + [plain] + tailS` outside the walk; the merged walk's gate adds one step per walk step, counted here
as `top c`. -/
def putCostW (l : Fin 4) (i : Nat) := putCost l i + i

theorem putW_mono (l : Fin 4) (h : i ≤ j) : putCostW l i ≤ putCostW l j := by
  have := put_mono l h; unfold putCostW; omega

def headS (l : Fin 4) (c : Nat) : Nat := 12 + (if l.val % 2 = 0 then 11 else if c < 2 then 13 else 12)
def tailS (l : Fin 4) (c : Nat) : Nat :=
  7 + (if c < (row91 l).plain+6 then 9 + (if memberIndex (row91 l) c = 0 then 7 else 8) else 10)
def loopS (l : Fin 4) (c : Nat) : Nat :=
  headS l c + 1 + (if plainAt l c then 1 else 0) + tailS l c + 3 * (row91 l).top c
def loopC (l : Fin 4) (c : Nat) : Nat := loopS l c + 3 + (if c < (row91 l).plain+6 then 3 else 0)

def extraS (l : Fin 4) : Nat → Nat
  | 0 => 1
  | c+1 => extraS l c + (loopS l c - (8 + (endCode (row91 l) c).length))
def extraC (l : Fin 4) : Nat → Nat
  | 0 => 1
  | c+1 => extraC l c + (loopC l c - (8 + (endCode (row91 l) c).length))

theorem end_le (l : Fin 4) (c : Nat) : (endCode (row91 l) c).length ≤ 6 := by
  unfold endCode pairCode rootCode
  split
  · split <;> simp
  · simp

theorem loopS_ge (l : Fin 4) (c : Nat) : 8 + (endCode (row91 l) c).length ≤ loopS l c := by
  have := end_le l c
  unfold loopS headS tailS; split_ifs <;> omega

theorem loopC_ge (l : Fin 4) (c : Nat) : loopS l c ≤ loopC l c := by
  unfold loopC; omega

def bodyPrice (l : Fin 4) (i c : Nat) : ExecCost :=
  let d := putCostW l (i+offset l c) - putCostW l i
  (total l c).add ⟨d+extraS l c,d+extraC l c,0,0⟩

def price (l : Fin 4) (i c : Nat) : ExecCost :=
  (ExecCost.mk 1 1 0 0).add (bodyPrice l i c)

def fee (l : Fin 4) (i c : Nat) : ExecCost :=
  (ExecCost.mk (loopS l c) (loopC l c) 0 0).add
    ((cost l c i ((row91 l).top c)).add ⟨(row91 l).top c + 1, (row91 l).top c + 1, 0, 0⟩)

theorem price_succ (l : Fin 4) (i c : Nat) :
    bodyPrice l i (c+1) = (bodyPrice l i c).add (fee l (i+offset l c) c) := by
  have h := put_mono l (show i ≤ i+offset l c by omega)
  have k := put_mono l (show i+offset l c ≤ i+offset l c+(row91 l).top c+1 by omega)
  have g1 := loopS_ge l c
  have g2 := loopC_ge l c
  simp only [bodyPrice,putCostW,fee,total,charge,cost,ExecCost.add,offset,extraS,extraC,← Nat.add_assoc,
    ExecCost.mk.injEq]
  omega


def plainFee (l : Fin 4) (c : Nat) :=
  (charge l c).add ⟨loopS l c - (8 + (endCode (row91 l) c).length),
    loopC l c - (8 + (endCode (row91 l) c).length),0,0⟩
def plainPrice (l : Fin 4) (c : Nat) := (total l c).add ⟨extraS l c,extraC l c,0,0⟩

theorem plainPrice_succ (l : Fin 4) (c : Nat) :
    plainPrice l (c+1) = (plainPrice l c).add (plainFee l c) := by
  simp only [plainPrice,plainFee,total,extraS,extraC,ExecCost.add,ExecCost.mk.injEq]; omega

end Trace.Compact
end Survive.Fold91
end ShrincsGolfCandidate.S2769.Machine
