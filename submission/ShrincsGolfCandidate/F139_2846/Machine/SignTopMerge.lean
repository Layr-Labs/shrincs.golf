import ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeMerge
import ShrincsGolfCandidate.F139_2846.Machine.SignMerge
import ShrincsGolfCandidate.F139_2846.Machine.SignTopFrame

namespace ShrincsGolfCandidate.F139_2846.Machine.SignTopMerge

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer
open ShrincsGolfCandidate.F139_2846.Machine.SignTopFrame

set_option maxRecDepth 8000

shrincs_block mergeArgs := pathRun {} signImage sign_pc_merge_m 13 0x161c#64 SymState.init
shrincs_block convertBlock := pathRun {} signImage 0x16ac#64 23 0x164c#64 SymState.init

abbrev mergeClobbers : List Reg := [.x1, .x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16]

open private header from ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeMerge in
theorem merge (s : MachineState) (height first : Nat) (left right : NodeM)
    (hh : height ≤ 8) (hf : first < 256) (hp : s.pc = 0x161c#64)
    (hHeight : s.getReg .x18 = BitVec.ofNat 64 height)
    (hFirst : s.getReg .x9 = BitVec.ofNat 64 first)
    (hl₀ : s.getReg .x21 = (packNodeM left).1) (hl₁ : s.getReg .x22 = (packNodeM left).2)
    (hr₀ : s.getReg .x10 = (packNodeM right).1) (hr₁ : s.getReg .x11 = (packNodeM right).2) :
    SimRun signImage s (qQuery (reqXmssNode 3 height (first / 2 ^ height) 0 left right)) 27
      (fun t ans c => t.pc = 0x164c#64 ∧ AnswerAt t ans ∧ RegsPreserved mergeClobbers s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1180, 0x11a0)] s t ∧ c = ⟨27, 156, 1, 1⟩) := by
  let u := mergeArgs.res.toState s
  have ho : ∀ o ∈ mergeArgs.res.st.obl, o.holds s := by simp [mergeArgs.res]
  obtain ⟨hs, _, _⟩ :=
    pathRun_sound {} signImage sign_pc_merge_m s 13 0x161c#64 SymState.init mergeArgs.res mergeArgs ho
  rw [← hp, SymState.init_toState] at hs
  change Steps signImage s 12 12 u at hs
  have hHeader : u.getReg .x10 = w0XmssNode 3 height (first / 2 ^ height) := by
    change (BinOp.eval (.w .sll) (s.getReg .x18) 12#64 |||
      (BinOp.eval (.w .srl) (s.getReg .x9) (s.getReg .x18) <<< 16)) + 800#64 = _
    rw [hHeight, hFirst]
    exact header first height hf hh
  have hRun := SignMerge.merge u _ 0#64 left right rfl hHeader rfl hl₀ hl₁ hr₀ hr₁
  refine (SimRun.steps_then hs hRun).conseq le_rfl ?_
  rintro t a c ⟨_, ⟨htPc, _, ha₀, ha₁, ha₂, ha₃, htReg, htMem, rfl⟩, _, rfl⟩ _
  have huReg : RegsPreserved [.x1, .x10, .x11, .x12, .x13, .x14, .x15] s u :=
    SymState.regsPreserved (st := mergeArgs.res.st) rfl s _
  have huRa : u.getReg .x1 = 0x164c#64 := rfl
  refine ⟨?_, ⟨ha₀, ha₁, ha₂, ha₃⟩, ?_, htMem, rfl⟩
  · rw [htPc, huRa]
    rfl
  · exact huReg.trans htReg (by intro r hr; simp at hr ⊢; tauto)
      (by intro r hr; simp at hr ⊢; tauto)

open private merkleHigh fixed_remu from ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer in
/-- Reduce the oracle digest into the two-word node representation used by the cache. -/
theorem convert (s : MachineState) (a : BitVec 256) (hp : s.pc = 0x164c#64) (ha : AnswerAt s a) :
    ∃ t, Steps signImage s 22 31 t ∧ t.pc = 0x16ac#64 ∧
      t.getReg .x10 = (merkleWords a).1 ∧ t.getReg .x11 = (merkleWords a).2 ∧
      RegsPreserved radixClobbers s t ∧ t.mem = s.mem := by
  have ho : ∀ o ∈ convertBlock.res.st.obl, o.holds s := by simp [convertBlock.res]
  obtain ⟨hs, _, _⟩ :=
    pathRun_sound {} signImage 0x16ac#64 s 23 0x164c#64 SymState.init
      convertBlock.res convertBlock ho
  rw [← hp, SymState.init_toState] at hs
  obtain ⟨h0, h1, h2, h3⟩ := ha
  refine ⟨convertBlock.res.toState s, hs, rfl, h0, ?_,
    SymState.regsPreserved (st := convertBlock.res.st) rfl s _, rfl⟩
  simpa (config := {decide := true}) [convertBlock.res, RegFile.get, E.eval, BinOp.eval,
    h1, h2, h3, fixed_remu, digitWord] using merkleHigh a

abbrev returnClobbers : List Reg := radixClobbers ++ mergeClobbers ++ restored

/-- Merge, convert and store one inner node before returning to the parent. -/
theorem merge_return (s caller : MachineState) (p : Word) (height first i : Nat) (left right : NodeM)
    (hh : height ≤ 8) (hf : first < 256) (hi : i < 512) (hv : StackValid p)
    (hp : s.pc = 0x161c#64) (hs : s.getReg .x2 = p) (hm : SavedAt s p caller)
    (hIndex : s.getReg .x8 = BitVec.ofNat 64 i) (hHeight : s.getReg .x18 = BitVec.ofNat 64 height)
    (hFirst : s.getReg .x9 = BitVec.ofNat 64 first)
    (hl₀ : s.getReg .x21 = (packNodeM left).1) (hl₁ : s.getReg .x22 = (packNodeM left).2)
    (hr₀ : s.getReg .x10 = (packNodeM right).1) (hr₁ : s.getReg .x11 = (packNodeM right).2) :
    SimRun signImage s (qQuery (reqXmssNode 3 height (first / 2 ^ height) 0 left right)) 65
      (fun t ans c => t.pc = (caller.getReg .x1 &&& ~~~1#64) ∧ t.getReg .x2 = p + 64#64 ∧
        SignTargets.NodeAt t i (loNodeM ans) ∧
        t.getReg .x10 = (merkleWords ans).1 ∧ t.getReg .x11 = (merkleWords ans).2 ∧
        (∀ j : Fin 8, t.getReg (savedReg j) = caller.getReg (savedReg j)) ∧
        RegsPreserved returnClobbers s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1180, 0x11a0), cacheRange i] s t ∧
        c = ⟨65, 203, 1, 1⟩) := by
  refine (merge s height first left right hh hf hp hHeight hFirst hl₀ hl₁ hr₀ hr₁).then_steps_var
    (M := 38) ?_
  rintro t a c ⟨htPc, htAns, htReg, htMem, rfl⟩ _
  obtain ⟨u, htu, huPc, huLo, huHi, huReg, huMem⟩ := convert t a htPc htAns
  have huSaved : SavedAt u p caller := by
    intro j
    let addr := p + BitVec.ofNat 64 (8 * j.val)
    have hmem : u.getMem addr = t.getMem addr := by simp only [MachineState.getMem, huMem]
    rw [hmem, htMem, hm j]
    intro r hr
    have hj := j.isLt
    have hlo := hv.1
    rw [stackAddress hv (by omega)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> right <;> simp only [Prod.snd] <;> omega
  obtain ⟨v, huv, hvPc, hvSp, hvNode, hvLo, hvHi, hvSaved, hvReg, hvMem⟩ :=
    finish u caller p i (loNodeM a) hi hv huPc
      ((huReg .x2 (by decide)).trans ((htReg .x2 (by decide)).trans hs))
      ((huReg .x8 (by decide)).trans ((htReg .x8 (by decide)).trans hIndex))
      huSaved huLo huHi
  have hReg : RegsPreserved returnClobbers s v := by
    intro r hr
    have ht : r ∉ mergeClobbers := by simp only [returnClobbers, List.mem_append, not_or] at hr; tauto
    have hu : r ∉ radixClobbers := by simp only [returnClobbers, List.mem_append, not_or] at hr; tauto
    have hv' : r ∉ .x12 :: restored := by
      simp only [returnClobbers, List.mem_append, not_or, List.mem_cons,
        mergeClobbers, List.not_mem_nil, or_false] at hr ⊢
      tauto
    rw [hvReg r hv', huReg r hu, htReg r ht]
  have hMem : MemEqOutside [(0x1000, 0x1040), (0x1180, 0x11a0), cacheRange i] s v :=
    (fun w hw => (hvMem w (fun r hr => hw r (by simp [hr]))).trans
      ((show u.getMem w = t.getMem w by simp only [MachineState.getMem, huMem]).trans
        (htMem w (fun r hr => hw r (by simp at hr ⊢; tauto)))))
  exact ⟨38, 47, v, le_rfl, htu.trans huv, hvPc, hvSp, hvNode, hvLo, hvHi, hvSaved, hReg, hMem, rfl⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignTopMerge
