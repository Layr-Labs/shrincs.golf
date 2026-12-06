import ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeReturn
import ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeIdeal
import ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeBase

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeFrame
open ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeReturn
open ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeIdeal
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer

abbrev callClobbers : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

def frame (sp k : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1320), (sp - 64 * k - 736, sp)]

def steps (k : Nat) : Nat := 53000 * 2 ^ k - 100
def cycles (k : Nat) : Nat := 260500 * 2 ^ k - 500
def blocks (k : Nat) : Nat := 1398 * 2 ^ k - 1

structure Post (s : MachineState) (sp k : Nat) (t : MachineState) (a : BitVec 256)
    (c : ExecCost) : Prop where
  pc : t.pc = (s.getReg .x1 &&& ~~~1#64)
  answer : AnswerAt t a
  low : t.getReg .x10 = (merkleWords a).1
  high : t.getReg .x11 = (merkleWords a).2
  regs : RegsPreserved callClobbers s t
  mem : MemEqOutside (frame sp k) s t
  cycles_le : c.cycles ≤ cycles k
  blocks_le : c.blocks ≤ blocks k

def LeafRun : Prop :=
  ∀ (s : MachineState) (seed : Node) (lf sp : Nat),
    lf < 256 → 0x1340 + 736 ≤ sp → sp ≤ MEMORY_BYTES → sp % 8 = 0 →
    s.pc = keygen_pc_wots_leaf → s.getReg .x2 = BitVec.ofNat 64 sp →
    s.getReg .x10 = BitVec.ofNat 64 lf →
    s.getMem 0#64 = seed.1 → s.getMem 8#64 = seed.2 →
    SimRun keygenImage s (leafAnswer seed lf) 52000
      (fun t a c => Post s sp 0 t a c ∧ c.cycles ≤ 250000)

theorem bigStack_lt (sp : Nat) (h : sp ≤ MEMORY_BYTES) : sp < 2 ^ 64 := by
  unfold MEMORY_BYTES at h
  omega

theorem parentStack (sp : Nat) (hlen : 64 ≤ sp) :
    BitVec.ofNat 64 sp = BitVec.ofNat 64 (sp - 64) + 64#64 := by
  rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add,
    Nat.sub_add_cancel hlen]

theorem subStackValid (sp : Nat) (hl : 0x1340 + 64 ≤ sp)
    (hh : sp ≤ MEMORY_BYTES) (ha : sp % 8 = 0) :
    StackValid (BitVec.ofNat 64 (sp - 64)) := by
  have h := bv_ofNat_toNat_of_lt (by have := bigStack_lt sp hh; omega : sp - 64 < 2 ^ 64)
  unfold StackValid
  rw [h]
  omega

theorem restoredCallee (s t : MachineState)
    (hsp : t.getReg .x2 = s.getReg .x2)
    (hRestored : ∀ j : Fin 7, t.getReg (savedReg j) = s.getReg (savedReg j))
    (hOther : ∀ r, r ∉ callClobbers → r ∉ restored → t.getReg r = s.getReg r) :
    RegsPreserved callClobbers s t := by
  intro r hr
  by_cases hm : r ∈ restored
  · simp only [restored, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hRestored 6
    · exact hsp
    · exact hRestored 5
    · exact hRestored 4
    · exact hRestored 3
    · exact hRestored 2
    · exact hRestored 1
    · exact hRestored 0
  · exact hOther r hr hm

theorem leafCase (hLeaf : LeafRun) (s : MachineState) (seed : Node) (lf sp : Nat)
    (hl : lf < 256) (hSpLow : 0x1340 + 736 ≤ sp)
    (hSpHigh : sp ≤ MEMORY_BYTES) (hAlign : sp % 8 = 0)
    (hpc : s.pc = keygen_pc_xmss_tree) (hsp : s.getReg .x2 = BitVec.ofNat 64 sp)
    (hHeight : s.getReg .x10 = (0 : Word)) (hFirst : s.getReg .x12 = BitVec.ofNat 64 lf)
    (hSeed0 : s.getMem 0#64 = seed.1) (hSeed1 : s.getMem 8#64 = seed.2) :
    SimRun keygenImage s (subtreeAnswer seed 0 lf) (steps 0) (Post s sp 0) := by
  let p := BitVec.ofNat 64 (sp - 64)
  have hp : StackValid p := subStackValid sp (by omega) hSpHigh hAlign
  have hStack : s.getReg .x2 = p + 64#64 := hsp.trans (parentStack sp (by omega))
  obtain ⟨u, hEnter, huPc, huSp, huLf, huSaved, huReg, huMem⟩ :=
    enter s p 0 hp hStack hpc hHeight
  have huPc' : u.pc = 0x1128#64 := huPc
  obtain ⟨v, hTail, hvPc, hvSp, hvLf, hvSaved, hvReg, hvMem⟩ :=
    leaf u s p hp huPc' huSp huSaved
  have hvSp' : v.getReg .x2 = BitVec.ofNat 64 sp := hvSp.trans (parentStack sp (by omega)).symm
  have hP : p.toNat = sp - 64 := bv_ofNat_toNat_of_lt (by have := bigStack_lt sp hSpHigh; omega)
  have hMem : MemEqOutside (frame sp 0) s v := by
    intro w hw
    have h := hw (sp - 64 * 0 - 736, sp) (by simp [frame])
    rw [hvMem, huMem w]
    intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    simp only [hP] at *
    omega
  have hMemSeed (w : Word) (hw : w.toNat < 0x1000) : v.getMem w = s.getMem w := by
    apply hMem
    intro r hr
    simp only [frame, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> left <;> simp <;> omega
  have hVreg : RegsPreserved callClobbers s v := restoredCallee s v (hvSp.trans hStack.symm) hvSaved (by
    intro r hc hr
    have hu : r ∉ [.x2, .x8] := by simp at hr ⊢; tauto
    have hv : r ∉ .x5 :: .x6 :: .x10 :: restored := by simp at hc hr ⊢; tauto
    exact (hvReg r hv).trans (huReg r hu))
  have hRun := hLeaf v seed lf sp hl hSpLow hSpHigh hAlign hvPc hvSp' (hvLf.trans (huLf.trans hFirst))
    ((hMemSeed _ (by decide)).trans hSeed0) ((hMemSeed _ (by decide)).trans hSeed1)
  refine (SimRun.steps_then (hEnter.trans hTail) hRun).conseq (by decide) ?_
  rintro t a c ⟨c', ⟨hPost, hcy⟩, _, rfl⟩ _
  have hRa : v.getReg .x1 = s.getReg .x1 := hvSaved 6
  refine ⟨by rw [hPost.pc, hRa], hPost.answer, hPost.low, hPost.high,
    hVreg.trans hPost.regs (fun _ h => h) (fun _ h => h), hMem.trans hPost.mem, ?_, ?_⟩
  · change 24 + c'.cycles ≤ 260000
    omega
  · simpa [ExecCost.add] using hPost.blocks_le

end ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeBase
