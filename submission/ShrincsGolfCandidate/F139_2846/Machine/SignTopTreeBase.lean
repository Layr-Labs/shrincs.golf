import ShrincsGolfCandidate.F139_2846.Machine.SignTopChildren
import ShrincsGolfCandidate.F139_2846.Machine.SignTopLeafCall
import ShrincsGolfCandidate.F139_2846.Machine.SignTopHeap
import ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeBase

namespace ShrincsGolfCandidate.F139_2846.Machine.SignTopTreeBase

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.SignTopFrame
open ShrincsGolfCandidate.F139_2846.Machine.SignTopHeap
open ShrincsGolfCandidate.F139_2846.Machine.SignTopChildren (ChildArgs)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeBase (callClobbers bigStack_lt parentStack)

set_option maxRecDepth 8000
set_option maxHeartbeats 500000

attribute [local irreducible] WotsSignIdeal.leaf SignTreeCache.build

def Frame (sp k i : Nat) (s t : MachineState) : Prop :=
  ∀ a : Word, (a.toNat < 0x1000 ∨ 0x1320 ≤ a.toNat) →
    (a.toNat < sp - (64 * k + 1024) ∨ sp ≤ a.toNat) →
    ¬ Contains k i a.toNat → t.getMem a = s.getMem a

def steps (k : Nat) : Nat := 60_000 * 2 ^ k - 1000
def cycles (k : Nat) : Nat := 501_000 * 2 ^ k - 1000

structure Post (s : MachineState) (sp k i : Nat) (t : MachineState) (tree : SignTreeCache.Tree)
    (c : ExecCost) : Prop where
  pc : t.pc = (s.getReg .x1 &&& ~~~1#64)
  low : t.getReg .x10 = (packNodeM tree.root).1
  high : t.getReg .x11 = (packNodeM tree.root).2
  regs : RegsPreserved callClobbers s t
  mem : Frame sp k i s t
  cache : CacheAt t k i tree
  time : c.cycles ≤ cycles k

abbrev leafFrame (sp : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1320), (sp - 960, sp)]

def LeafRun : Prop :=
  ∀ (s : MachineState) (seed : Node) (lf sp : Nat),
    lf < 256 → 0x6000 + 960 ≤ sp → sp ≤ MEMORY_BYTES → sp % 8 = 0 →
    SignTopLeafCall.AtLeaf s (BitVec.ofNat 64 (sp + 64)) (BitVec.ofNat 64 lf) →
    s.getMem 0#64 = seed.1 → s.getMem 8#64 = seed.2 →
    SimRun signImage s (WotsSignIdeal.leaf seed 3 lf 0#64) 58_000
      (fun t node c => t.pc = 0x16ac#64 ∧ t.getReg .x10 = (packNodeM node).1 ∧
        t.getReg .x11 = (packNodeM node).2 ∧ RegsPreserved callClobbers s t ∧
        MemEqOutside (leafFrame sp) s t ∧ c.cycles ≤ 499_000)

theorem subStackValid (sp : Nat) (hl : 0x6000 + 64 ≤ sp)
    (hh : sp ≤ MEMORY_BYTES) (ha : sp % 8 = 0) :
    StackValid (BitVec.ofNat 64 (sp - 64)) := by
  have hd := bigStack_lt sp hh
  unfold StackValid
  rw [bv_ofNat_toNat_of_lt (by omega)]
  omega

theorem restoredCallee (s t : MachineState)
    (hsp : t.getReg .x2 = s.getReg .x2)
    (hRestored : ∀ j : Fin 8, t.getReg (savedReg j) = s.getReg (savedReg j))
    (hOther : ∀ r, r ∉ callClobbers → r ∉ restored → t.getReg r = s.getReg r) :
    RegsPreserved callClobbers s t := by
  intro r hr
  by_cases hm : r ∈ restored
  · simp only [restored, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hRestored 7
    · exact hsp
    · exact hRestored 6
    · exact hRestored 5
    · exact hRestored 4
    · exact hRestored 3
    · exact hRestored 2
    · exact hRestored 1
    · exact hRestored 0
  · exact hOther r hr hm

shrincs_block leafBlock := pathRun {} signImage sign_pc_wots_leaf 11 0x1684#64 SymState.init

private theorem call_leaf (s : MachineState) (sp first : Word)
    (hp : s.pc = 0x1684#64) (hs : s.getReg .x2 = sp - 64#64)
    (hf : s.getReg .x9 = first) :
    ∃ t, Steps signImage s 10 10 t ∧ SignTopLeafCall.AtLeaf t sp first ∧
      RegsPreserved [.x1, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] s t ∧ t.mem = s.mem := by
  have ho : ∀ o ∈ leafBlock.res.st.obl, o.holds s := by simp [leafBlock.res]
  obtain ⟨hst, _, _⟩ := pathRun_sound {} signImage sign_pc_wots_leaf s 11 0x1684#64
    SymState.init leafBlock.res leafBlock ho
  rw [← hp, SymState.init_toState] at hst
  exact ⟨_, hst, ⟨rfl, hs, rfl, hf, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    SymState.regsPreserved (st := leafBlock.res.st) rfl s _, rfl⟩

/-- The height-zero recursion calls the layer-3 WOTS leaf and caches its node. -/
theorem leafCase (hLeaf : LeafRun) (s : MachineState) (seed : Node) (lf i sp : Nat)
    (hl : lf < 256) (hi : i < 512) (hlo : 0x6000 + 1024 ≤ sp) (hhi : sp ≤ MEMORY_BYTES)
    (ha : sp % 8 = 0) (harg : ChildArgs s (BitVec.ofNat 64 sp) 0 i lf (s.getReg .x1))
    (h0 : s.getMem 0#64 = seed.1) (h1 : s.getMem 8#64 = seed.2) :
    SimRun signImage s (SignTreeCache.build seed 3 0#64 0 lf) (steps 0) (Post s sp 0 i) := by
  let m := sp - 64
  let p := BitVec.ofNat 64 m
  have hp := subStackValid sp (by omega) hhi ha
  have hpNat : p.toNat = m := bv_ofNat_toNat_of_lt (by have := bigStack_lt sp hhi; dsimp [m]; omega)
  have hStack : BitVec.ofNat 64 sp = p + 64#64 := parentStack sp (by omega)
  obtain ⟨u, hsu, huPc, huSp, huI, huF, huSaved, huReg, huMem⟩ :=
    enter s p 0#64 hp (harg.sp.trans hStack) harg.pc harg.height
  have hsub : BitVec.ofNat 64 sp - 64#64 = p := by
    rw [hStack]
    exact BitVec.add_sub_cancel _ _
  obtain ⟨v, huv, hvAt, hvReg, hvMem⟩ :=
    call_leaf u (BitVec.ofNat 64 sp) (BitVec.ofNat 64 lf) huPc (huSp.trans hsub.symm)
      (huF.trans harg.leaf)
  have hvAt' : SignTopLeafCall.AtLeaf v (BitVec.ofNat 64 (m + 64)) (BitVec.ofNat 64 lf) := by
    rw [show m + 64 = sp by dsimp [m]; omega]
    exact hvAt
  have hvSeed (a : Word) (haddr : a.toNat < 0x1000) : v.getMem a = s.getMem a := by
    rw [MachineState.getMem, hvMem, ← MachineState.getMem, huMem a]
    intro r hr
    rcases List.mem_singleton.mp hr with rfl
    exact .inl (by simp only [Prod.fst, hpNat]; dsimp [m]; omega)
  have hRun := hLeaf v seed lf m hl (by dsimp [m]; omega) (by dsimp [m]; omega)
    (by dsimp [m]; omega) hvAt' ((hvSeed _ (by decide)).trans h0) ((hvSeed _ (by decide)).trans h1)
  have hExit := hRun.then_steps_var (M := 16)
    (Q := fun t node c => Post s sp 0 i t ⟨node, fun _ _ => node⟩ ((ExecCost.mk 22 22 0 0).add c))
    (by
      rintro w node c ⟨hwPc, hwLo, hwHi, hwReg, hwMem, hwCycle⟩ _
      have hwSp : w.getReg .x2 = p := (hwReg .x2 (by decide)).trans
        ((hvReg .x2 (by decide)).trans huSp)
      have hwIndex : w.getReg .x8 = BitVec.ofNat 64 i := (hwReg .x8 (by decide)).trans
        ((hvReg .x8 (by decide)).trans (huI.trans harg.index))
      have hwSaved : SavedAt w p s := by
        intro j
        rw [hwMem _, MachineState.getMem, hvMem, ← MachineState.getMem, huSaved j]
        intro r hr
        have hj := j.isLt
        rw [stackAddress hp (by omega), hpNat]
        simp only [leafFrame, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> right <;> simp only [Prod.snd] <;> (dsimp [m]; omega)
      obtain ⟨t, hwt, htPc, htSp, htCache, htLo, htHi, htSaved, htReg, htMem⟩ :=
        finish w s p i node hi hp hwPc hwSp hwIndex hwSaved hwLo hwHi
      refine ⟨16, 16, t, le_rfl, hwt, ⟨htPc, htLo, htHi, ?_, ?_, ?_, ?_⟩⟩
      · apply restoredCallee s t (htSp.trans (hStack.symm.trans harg.sp.symm)) htSaved
        intro r hr hr'
        rw [htReg r (by simp at hr hr' ⊢; tauto), hwReg r hr,
          hvReg r (by simp at hr ⊢; tauto), huReg r (by simp at hr' ⊢; tauto)]
      · intro a hq hs hc
        have hm₀ := huMem a (by
          intro r hr
          rcases List.mem_singleton.mp hr with rfl
          simp only [Prod.fst, Prod.snd, hpNat, m]
          omega)
        have hm₁ := hwMem a (by
          intro r hr
          simp only [leafFrame, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact hq
          · simp only [Prod.fst, Prod.snd, m]
            omega)
        have hm₂ := htMem a (by
          intro r hr
          rcases List.mem_singleton.mp hr with rfl
          by_cases h : a.toNat < (cacheRange i).1
          · exact .inl h
          · exact .inr (Nat.le_of_not_gt (fun h' => hc (own 0 i a.toNat (Nat.le_of_not_gt h) h'))))
        exact hm₂.trans (hm₁.trans ((show v.getMem a = u.getMem a by simp only [MachineState.getMem, hvMem]).trans hm₀))
      · intro d hd j hj
        have hd₀ : d = 0 := by omega
        subst d
        have hj₀ : j = 0 := by simpa using hj
        subst j
        simpa using htCache
      · change 22 + (c.cycles + 16) ≤ 500_000
        omega)
  have hMap := (SimRun.steps_then (hsu.trans huv) hExit).map (fun n => SignTreeCache.Tree.mk n (fun _ _ => n))
  simp only [SignTreeCache.build, map_eq_bind_pure_comp, Function.comp_def] at hMap ⊢
  refine hMap.conseq (by decide) ?_
  rintro t tree c ⟨n, ⟨d, hPost, _, rfl⟩, rfl⟩ _
  exact hPost

end ShrincsGolfCandidate.F139_2846.Machine.SignTopTreeBase
