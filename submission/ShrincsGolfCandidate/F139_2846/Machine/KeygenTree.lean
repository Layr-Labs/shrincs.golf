import ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeChildren
import ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeFinish

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenTree

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeBase
open ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeFrame
open ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeReturn
open ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeIdeal
open ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeFinish

set_option maxRecDepth 8000

private abbrev otherClobbers : List Reg := callClobbers ++ restored

private theorem kept {r : Reg} (hr : r ∉ otherClobbers) : r ∉ callClobbers ∧ r ∉ restored := by
  simpa only [otherClobbers, List.mem_append, not_or] using hr

private theorem seed_preserved {s t : MachineState} {sp k : Nat} (hsp : 0x1340 + 64 * k + 736 ≤ sp)
    (hm : MemEqOutside (frame sp k) s t) (w : Word) (hw : w.toNat < 0x1000) :
    t.getMem w = s.getMem w := by
  apply hm
  intro r hr
  simp only [frame, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> left <;> simp <;> omega

private theorem saved_preserved {s t caller : MachineState} {sp k : Nat}
    (hsp : 0x1340 ≤ sp) (hh : sp + 64 ≤ MEMORY_BYTES)
    (hs : SavedAt s (BitVec.ofNat 64 sp) caller)
    (hm : MemEqOutside (frame sp k) s t) : SavedAt t (BitVec.ofNat 64 sp) caller := by
  intro j
  have hj := j.isLt
  have hn : (BitVec.ofNat 64 sp + BitVec.ofNat 64 (8 * (j.val + 1))).toNat =
      sp + 8 * (j.val + 1) := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold MEMORY_BYTES at hh
    omega
  rw [hm _]
  · exact hs j
  · intro r hr
    simp only [frame, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> right <;> simp [hn] <;> omega

private theorem childFrame {s t : MachineState} (sp k : Nat)
    (hm : MemEqOutside (frame (sp - 64) k) s t) : MemEqOutside (frame sp (k + 1)) s t := by
  apply hm.mono
  intro w hw r hr
  simp only [frame, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hw _ (by simp [frame])
  · have h := hw (sp - 64 * (k + 1) - 736, sp) (by simp [frame])
    simp only [Prod.fst, Prod.snd] at h ⊢
    omega

private theorem parentFrame {s t : MachineState} (sp k : Nat) (hsp : 64 ≤ sp)
    (hm : MemEqOutside [(sp - 64, sp - 64 + 64)] s t) : MemEqOutside (frame sp (k + 1)) s t := by
  apply hm.mono
  intro w hw r hr
  rw [List.mem_singleton] at hr
  subst r
  have h := hw (sp - 64 * (k + 1) - 736, sp) (by simp [frame])
  simp only [Prod.fst, Prod.snd] at h ⊢
  omega

private theorem mergeFrame {s t : MachineState} (sp k : Nat)
    (hm : MemEqOutside [(0x1000, 0x1040), (0x1180, 0x11a0)] s t) :
    MemEqOutside (frame sp k) s t := by
  apply hm.mono
  intro w hw r hr
  have h := hw (0x1000, 0x1320) (by simp [frame])
  simp only [frame, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> simp at h ⊢ <;> omega

private theorem step_budget (k : Nat) :
    18 + steps k + (9 + steps k + 59) ≤ steps (k + 1) := by
  have hp : 0 < (2 : Nat) ^ k := by positivity
  simp only [steps, pow_succ]
  omega

private theorem cycle_budget (k c₀ c₁ : Nat) (h₀ : c₀ ≤ 18 + cycles k) (h₁ : c₁ ≤ 9 + cycles k) :
    c₀ + (c₁ + 197) ≤ cycles (k + 1) := by
  have h : c₀ + (c₁ + 197) ≤ 2 * cycles k + 224 := by omega
  refine h.trans ?_
  unfold cycles
  rw [pow_succ, ← Nat.mul_assoc]
  have hp : 0 < (2 : Nat) ^ k := by positivity
  have hq : 500 ≤ 260500 * (2 : Nat) ^ k := by omega
  generalize 260500 * (2 : Nat) ^ k = q at *
  omega

private theorem block_budget (k c₀ c₁ : Nat) (h₀ : c₀ ≤ blocks k) (h₁ : c₁ ≤ blocks k) :
    c₀ + (c₁ + 1) ≤ blocks (k + 1) := by
  have hp : 0 < (2 : Nat) ^ k := by positivity
  simp only [blocks, pow_succ] at h₀ h₁ ⊢
  omega

/-- Simulate the tree's postorder recursion. The parent stack frame
    survives both recursive calls, and the final merge remains in HASH memory. -/
theorem subtree (hLeaf : LeafRun) (seed : Node) (k idx sp : Nat) (s : MachineState)
    (hHeight : k ≤ 8) (hLeaves : (idx + 1) * 2 ^ k ≤ 256)
    (hStackLow : 0x1340 + 64 * k + 736 ≤ sp) (hStackHigh : sp ≤ MEMORY_BYTES)
    (hAlign : sp % 8 = 0) (hpc : s.pc = keygen_pc_xmss_tree)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 sp) (hArgH : s.getReg .x10 = BitVec.ofNat 64 k)
    (hFirst : s.getReg .x12 = BitVec.ofNat 64 (idx * 2 ^ k))
    (hSeed0 : s.getMem 0#64 = seed.1) (hSeed1 : s.getMem 8#64 = seed.2) :
    SimRun keygenImage s (subtreeAnswer seed k idx) (steps k) (Post s sp k) := by
  induction k generalizing idx sp s with
  | zero =>
    exact leafCase hLeaf s seed idx sp (by simpa using hLeaves) hStackLow hStackHigh hAlign hpc hsp
      hArgH (by simpa using hFirst) hSeed0 hSeed1
  | succ k ih =>
    let m := sp - 64
    let p := BitVec.ofNat 64 m
    let lf := idx * 2 ^ (k + 1)
    have hPow : 0 < (2 : Nat) ^ k := by positivity
    have hBound : (2 * idx + 1 + 1) * 2 ^ k ≤ 256 := by
      convert hLeaves using 1
      rw [pow_succ]
      ring
    have hLeftFirst : (2 * idx) * 2 ^ k = lf := by simp only [lf, pow_succ]; ring
    have hRightFirst : (2 * idx + 1) * 2 ^ k = lf + 2 ^ k := by simp only [lf, pow_succ]; ring
    have hLeftBound : (2 * idx + 1) * 2 ^ k ≤ 256 :=
      (Nat.mul_le_mul_right _ (by omega)).trans hBound
    have hRightLf : lf + 2 ^ k < 256 := by
      rw [← hRightFirst]
      rw [Nat.add_mul, one_mul] at hBound
      omega
    have hLf : lf < 256 := by omega
    have hp : StackValid p := subStackValid sp (by omega) hStackHigh hAlign
    have hP : p.toNat = m := bv_ofNat_toNat_of_lt (by have := bigStack_lt sp hStackHigh; dsimp [m]; omega)
    have hSsp : s.getReg .x2 = p + 64#64 := hsp.trans (parentStack sp (by omega))
    have hLow : 0x1340 + 64 * k + 736 ≤ m := by dsimp [m]; omega
    have hHigh : m + 64 ≤ MEMORY_BYTES := by dsimp [m]; omega
    have hAlign' : m % 8 = 0 := by dsimp [m]; omega
    have hPos : BitVec.ofNat 64 (k + 1) ≠ (0 : Word) := by
      intro he
      have h := congrArg BitVec.toNat he
      rw [bv_ofNat_toNat_of_lt (by omega : k + 1 < 2 ^ 64)] at h
      exact (Nat.succ_ne_zero k) h
    obtain ⟨u, huSteps, huPc, huSp, huLf, huSaved, huReg, huMem⟩ :=
      enter s p (BitVec.ofNat 64 (k + 1)) hp hSsp hpc hArgH
    have huPc' : u.pc = 0x1078#64 := by
      change u.pc = (if BitVec.ofNat 64 (k + 1) = (0 : Word) then 0x1128#64 else 0x1078#64) at huPc
      rwa [if_neg hPos] at huPc
    obtain ⟨v, hvSteps, hvPc, hvRa, hvH, hvLf, hvHeight, hvChild, hvReg, hvMem⟩ :=
      KeygenTreeChildren.left u k lf (by omega) huPc' ((huReg .x10 (by decide)).trans hArgH)
        (huLf.trans hFirst)
    have hvSp := (hvReg .x2 (by decide)).trans huSp
    have hvSeed (a : Word) (ha : a.toNat < 0x1000) : v.getMem a = s.getMem a := by
      rw [hvMem, huMem a]
      intro r hr
      simp only [List.mem_singleton] at hr
      subst r
      exact .inl (by simp only [Prod.fst, hP]; omega)
    have hLeft := ih (2 * idx) m v (by omega) hLeftBound hLow (by omega) hAlign' hvPc hvSp hvH
      (by rw [hLeftFirst]; exact hvLf)
      ((hvSeed _ (by decide)).trans hSeed0) ((hvSeed _ (by decide)).trans hSeed1)
    have hLeft' : SimRun keygenImage v (KeygenIdeal.subtree seed k (2 * idx)) (steps k)
        (fun t l c => ∃ a, Post v m k t a c ∧ l = loNodeM a) := by
      rw [subtree_eq]
      exact hLeft.map loNodeM
    have hInit : MemEqOutside (frame sp (k + 1)) s v :=
      parentFrame sp k (by omega) (fun a ha => (hvMem a).trans (huMem a (by simpa only [hP] using ha)))
    have hvOther : RegsPreserved otherClobbers s v :=
      huReg.trans hvReg (fun _ hr => reg_mem_of_subset (by decide) hr)
        (fun _ hr => reg_mem_of_subset (by decide) hr)
    have hLeftRun := SimRun.steps_then (huSteps.trans hvSteps) hLeft'
    have hRun := hLeftRun.bind_accumulate (P := Post s sp (k + 1)) (ideal₂ := fun l => do
      let r ← KeygenIdeal.subtree seed k (2 * idx + 1)
      qQuery (reqXmssNode 3 (k + 1) idx 0 l r)) (m₂ := 9 + steps k + 59) (by
      rintro t l c ⟨c₀, ⟨a, hL, rfl⟩, _, rfl⟩ _
      have htPc : t.pc = 0x1098#64 := by rw [hL.pc, hvRa] <;> rfl
      have htLf : t.getReg .x8 = BitVec.ofNat 64 lf :=
        (hL.regs .x8 (by decide)).trans ((hvReg .x8 (by decide)).trans (huLf.trans hFirst))
      obtain ⟨w, hwSteps, hwPc, hwRa, hwH, hwLf, hwL0, hwL1, hwReg, hwMem⟩ :=
        KeygenTreeChildren.right t k lf (loNodeM a) (by omega) hRightLf htPc
          ((hL.regs .x19 (by decide)).trans hvChild) htLf hL.low hL.high
      have hwSp := (hwReg .x2 (by decide)).trans ((hL.regs .x2 (by decide)).trans hvSp)
      have hwSeed (b : Word) (hb : b.toNat < 0x1000) : w.getMem b = s.getMem b :=
        (hwMem b).trans ((seed_preserved hLow hL.mem b hb).trans (hvSeed b hb))
      have hRight := ih (2 * idx + 1) m w (by omega) hBound hLow (by omega) hAlign'
        hwPc hwSp hwH (by rw [hRightFirst]; exact hwLf)
        ((hwSeed _ (by decide)).trans hSeed0) ((hwSeed _ (by decide)).trans hSeed1)
      have hRight' : SimRun keygenImage w (KeygenIdeal.subtree seed k (2 * idx + 1)) (steps k)
          (fun t r c => ∃ a, Post w m k t a c ∧ r = loNodeM a) := by
        rw [subtree_eq]
        exact hRight.map loNodeM
      exact (SimRun.steps_then hwSteps hRight').bind_accumulate (m₂ := 59) (by
        rintro z r cR ⟨c₁, ⟨b, hR, rfl⟩, _, rfl⟩ _
        have hzPc : z.pc = 0x10bc#64 := by rw [hR.pc, hwRa] <;> rfl
        have hSaveV : SavedAt v p s := fun j => (hvMem _).trans (huSaved j)
        have hSaveT := saved_preserved (by omega : 0x1340 ≤ m) hHigh hSaveV hL.mem
        have hSaveW : SavedAt w p s := fun j => (hwMem _).trans (hSaveT j)
        have hSaveZ := saved_preserved (by omega : 0x1340 ≤ m) hHigh hSaveW hR.mem
        have hzSp := (hR.regs .x2 (by decide)).trans hwSp
        have hzLf := (hR.regs .x8 (by decide)).trans ((hwReg .x8 (by decide)).trans htLf)
        have hzH := (hR.regs .x9 (by decide)).trans
          ((hwReg .x9 (by decide)).trans ((hL.regs .x9 (by decide)).trans hvHeight))
        have hMerge := merge_return z s p lf (k + 1) (loNodeM a) (loNodeM b) hp hLf hHeight hzPc
          hzSp hSaveZ hzLf hzH ((hR.regs .x20 (by decide)).trans hwL0)
          ((hR.regs .x21 (by decide)).trans hwL1) hR.low hR.high
        have hIdx : lf / 2 ^ (k + 1) = idx := Nat.mul_div_cancel _ (by positivity)
        rw [hIdx] at hMerge
        refine hMerge.conseq le_rfl ?_
        rintro y ans cM ⟨hyPc, hySp, hyAns, hy0, hy1, hySaved, hyReg, hyMem, rfl⟩ _
        have hCallee : RegsPreserved callClobbers s y :=
          restoredCallee s y (hySp.trans hSsp.symm) hySaved (by
            intro r hr hr'
            have he : r ∉ otherClobbers := by
              simpa only [otherClobbers, List.mem_append, not_or] using And.intro hr hr'
            have hn : r ∉ [.x1, .x10, .x11, .x12, .x20, .x21] := by simp at hr hr' ⊢; tauto
            exact (hyReg r he).trans ((hR.regs r hr).trans
              ((hwReg r hn).trans ((hL.regs r hr).trans (hvOther r he)))))
        have hMem := hInit.trans ((childFrame sp k hL.mem).trans
          ((childFrame sp k (fun q hq => (hR.mem q hq).trans (hwMem q))).trans
            (mergeFrame sp (k + 1) hyMem)))
        refine ⟨hyPc, hyAns, hy0, hy1, hCallee, hMem, ?_, ?_⟩
        · exact cycle_budget k _ _ (Nat.add_le_add_left hL.cycles_le 18)
            (Nat.add_le_add_left hR.cycles_le 9)
        · change (0 + c₀.blocks) + ((0 + c₁.blocks) + 1) ≤ blocks (k + 1)
          simpa using block_budget k _ _ hL.blocks_le hR.blocks_le))
    exact hRun.conseq (step_budget k) (fun _ _ _ hp _ => hp)

end ShrincsGolfCandidate.F139_2846.Machine.KeygenTree
