import ShrincsGolfCandidate.F139_2846.Machine.VerifyChainLoop
import ShrincsGolfCandidate.F139_2846.Machine.VerifyStart
import ShrincsGolfCandidate.F139_2846.Machine.VerifyHtIdeal

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtChain

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyChainLoop

set_option maxRecDepth 8000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

abbrev stack : Word := VerifyStart.stack - 160#64
abbrev input : Word := stack + 8#64
abbrev output : Word := stack + 32#64
private abbrev spill : Word := stack - 8#64
private abbrev stride : Word := 0x100000000#64

abbrev ranges : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1180, 0x11a0), (spill.toNat, stack.toNat),
    (input.toNat, input.toNat + 48)]

abbrev clobbers : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
  .x28, .x29, .x30, .x31]

private def seed (sp : Word) (copy : Bool) : SymState :=
  let regs := RegFile.init.set .x2 (.c sp)
  let regs := if copy then (regs.set .x17 (.c input)).set .x6 (.c output) else regs
  { SymState.init with regs := regs }

private theorem seed_eq (s : MachineState) (pc sp : Word) (copy : Bool)
    (hpc : s.pc = pc) (hsp : s.getReg .x2 = sp)
    (h17 : copy = true → s.getReg .x17 = input)
    (h6 : copy = true → s.getReg .x6 = output) :
    (seed sp copy).toState s pc = s := by
  refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
  funext r
  cases copy <;> cases r <;> first | rfl | exact hsp.symm | exact (h17 rfl).symm | exact (h6 rfl).symm

shrincs_block branch := symRun {} verify_block_290c 0x290c#64 4
shrincs_block setupBlock := symRunAux {} verify_block_2918 0x2918#64 17 (seed stack true)
shrincs_block restoreBlock := symRunAux {} verify_block_29e4 0x29e4#64 3 (seed (stack - 16#64) false)
shrincs_block copyBlock := symRunAux {} verify_block_29ec 0x29ec#64 8 (seed stack true)

private theorem copy_run (s : MachineState) (n : NodeC) (hpc : s.pc = 0x29ec#64)
    (hsp : s.getReg .x2 = stack) (hi : s.getReg .x17 = input) (ho : s.getReg .x6 = output)
    (hn : SlotAt s input n) :
    ∃ t, Steps verifyImage s 7 7 t ∧ t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      SlotAt t output n ∧ RegsPreserved clobbers s t ∧ MemEqOutside ranges s t := by
  let t := copyBlock.res.toState s
  have hb : ∀ o ∈ copyBlock.res.st.obl, o.holds s := by simp [copyBlock.res]
  have hs := (symRunAux_sound {} verifyImage s verify_block_29ec 0x29ec#64 8 (seed stack true)
    copyBlock.res copyBlock codeAt_verify_block_29ec hb).1
  rw [seed_eq s _ _ true hpc hsp (fun _ => hi) (fun _ => ho)] at hs
  refine ⟨t, hs, rfl, hn, ?_, ?_⟩
  · intro j hj
    cases j <;> first | rfl | exact hsp.symm | exact False.elim (hj (by decide))
  · apply SymState.memEqOutside s
    intro kv hk w hw
    have hr := hw (input.toNat, input.toNat + 48) (by simp [ranges])
    simp only [copyBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> intro he <;> rw [he] at hr <;> simp only [Addr.eval] at hr <;> exact (by decide : ¬ _) hr

private theorem restore (s : MachineState) (hpc : s.pc = 0x29e4#64)
    (hsp : s.getReg .x2 = stack - 16#64) :
    ∃ t, Steps verifyImage s 2 2 t ∧ t.pc = 0x29ec#64 ∧ t.getReg .x2 = stack ∧
      t.getReg .x8 = s.getMem spill ∧ t.mem = s.mem ∧ RegsPreserved [.x2, .x8] s t := by
  have ho : ∀ o ∈ restoreBlock.res.st.obl, o.holds s := by simp [restoreBlock.res]
  have hs := (symRunAux_sound {} verifyImage s verify_block_29e4 0x29e4#64 3 _
    restoreBlock.res restoreBlock codeAt_verify_block_29e4 ho).1
  rw [seed_eq s _ _ false hpc hsp (by simp) (by simp)] at hs
  exact ⟨_, hs, rfl, rfl, rfl, rfl, SymState.regsPreserved (st := restoreBlock.res.st) rfl s _⟩

private theorem setup (s : MachineState) (tree : Word) (l lf ch st n : Nat) (node : NodeC)
    (hpc : s.pc = 0x2918#64) (hsp : s.getReg .x2 = stack)
    (hi : s.getReg .x17 = input) (ho : s.getReg .x6 = output)
    (h12 : s.getReg .x12 = w0WotsStep l lf ch 0) (h13 : s.getReg .x13 = tree)
    (h14 : s.getReg .x14 = stride) (h15 : s.getReg .x15 = BitVec.ofNat 64 st)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (st + n)) (hst : st + n ≤ 70) (hslot : SlotAt s input node) :
    ∃ t, Steps verifyImage s 16 19 t ∧ t.pc = 0x2958#64 ∧
      LoopState t input (w0WotsStep l lf ch st) stride tree (BitVec.ofNat 64 n) node ∧
      t.getReg .x2 = stack - 16#64 ∧ t.getReg .x6 = output ∧
      t.getMem spill = s.getReg .x8 ∧
      RegsPreserved (.x2 :: clobbers) s t ∧ MemEqOutside ranges s t := by
  let t := setupBlock.res.toState s
  have hb : ∀ o ∈ setupBlock.res.st.obl, o.holds s := by simp [setupBlock.res]
  have hs := (symRunAux_sound {} verifyImage s verify_block_2918 0x2918#64 17 (seed stack true)
    setupBlock.res setupBlock codeAt_verify_block_2918 hb).1
  rw [seed_eq s _ _ true hpc hsp (fun _ => hi) (fun _ => ho)] at hs
  have hh : t.getReg .x15 = w0WotsStep l lf ch st := by
    change s.getReg .x14 * ((s.getReg .x15 <<< 32) >>> 32) + s.getReg .x12 = _
    rw [h12, h14, h15]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, w0WotsStep, stride]
    have hst' : st % 256 = st := Nat.mod_eq_of_lt (by omega)
    rw [hst']
    omega
  have hn : t.getReg .x13 = BitVec.ofNat 64 n := by
    change s.getReg .x16 - s.getReg .x15 = _
    rw [h16, h15, bv_ofNat_sub (by omega) (by omega), Nat.add_sub_cancel_left]
  refine ⟨t, hs, rfl, ⟨rfl, rfl, rfl, rfl, h14, hh, hn, hslot, hslot.2.2, ⟨h13, rfl, rfl, rfl, rfl⟩⟩,
    rfl, rfl, rfl, SymState.regsPreserved (st := setupBlock.res.st) rfl s _, ?_⟩
  apply SymState.memEqOutside s
  intro kv hk w hw
  have hReq := hw (0x1000, 0x1040) (by simp [ranges])
  have hSpill := hw (spill.toNat, stack.toNat) (by simp [ranges])
  simp only [setupBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> intro he <;>
    first | (rw [he] at hReq; simp only [Addr.eval] at hReq; exact (by decide : ¬ _) hReq) |
      (rw [he] at hSpill; simp only [Addr.eval] at hSpill; exact (by decide : ¬ _) hSpill)

private theorem ideal_chain (l : Fin 4) (lf ch : Nat) (tree : Word) (st : Nat) (node : NodeC) (n : Nat) :
    VerifyBgsRound.chain (fun i => VerifyChainQuery.request (w0WotsStep l.val lf ch i) tree) st node n =
      VerifyHtIdeal.chain l lf ch tree st node n := by
  induction n generalizing st node with
  | zero => rfl
  | succ n ih =>
    simp only [VerifyBgsRound.chain, VerifyHtIdeal.chain]
    congr 1
    funext a
    exact ih _ _

private theorem header_next (l : Fin 4) (lf ch i : Nat) (hi : i < 70) :
    w0WotsStep l.val lf ch i + stride = w0WotsStep l.val lf ch (i + 1) := by
  unfold w0WotsStep
  have h : BitVec.ofNat 64 (2 ^ 32) = stride := rfl
  rw [Nat.mod_eq_of_lt (by omega : i < 256), Nat.mod_eq_of_lt (by omega : i + 1 < 256),
    ← h, bv_ofNat_add]
  apply congrArg (BitVec.ofNat 64)
  omega

/-- Run `chain` using the input and output slots in the WOTS verifier's frame. -/
theorem run (s : MachineState) (l : Fin 4) (lf ch st n : Nat) (node : NodeC) (tree : Word)
    (hpc : s.pc = verify_pc_chain) (hsp : s.getReg .x2 = stack)
    (hi : s.getReg .x11 = input) (ho : s.getReg .x10 = output)
    (h12 : s.getReg .x12 = w0WotsStep l.val lf ch 0) (h13 : s.getReg .x13 = tree)
    (h14 : s.getReg .x14 = stride) (h15 : s.getReg .x15 = BitVec.ofNat 64 st)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (st + n)) (hst : st + n ≤ 70) (hslot : SlotAt s input node) :
    SimRun verifyImage s (VerifyHtIdeal.chain l lf ch tree st node n) (28 + 35 * n)
      (fun t a c => t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ SlotAt t output a ∧
        RegsPreserved clobbers s t ∧ MemEqOutside ranges s t ∧
        c = ⟨(if n = 0 then 10 else 28) + 35 * n, (if n = 0 then 10 else 31) + 173 * n, n, n⟩) := by
  let u := branch.res.toState s
  have hsu : Steps verifyImage s 3 3 u := symRun_sound branch codeAt_verify_block_290c s hpc (by simp [branch.res, Result.obligs, Oblig.all])
  have hr : RegsPreserved clobbers s u := SymState.regsPreserved (st := branch.res.st) rfl s _
  have hp : u.pc = if n = 0 then 0x29ec#64 else 0x2918#64 := by
    change (if s.getReg .x16 == s.getReg .x15 then 0x29ec#64 else 0x2918#64) = _
    rw [h16, h15]
    have he : BitVec.ofNat 64 (st + n) = BitVec.ofNat 64 st ↔ n = 0 := by
      constructor
      · intro he
        have h := congrArg BitVec.toNat he
        simp only [BitVec.toNat_ofNat] at h
        omega
      · rintro rfl
        simp
    simp only [beq_iff_eq, he]
  by_cases hn : n = 0
  · subst n
    obtain ⟨t, hut, ht, hsn, hrt, hmt⟩ := copy_run u node hp hsp hi ho hslot
    refine (SimRun.of_steps_val node (hsu.trans hut)).conseq (by decide) ?_
    rintro t' a c ⟨rfl, rfl, rfl⟩ _
    exact ⟨ht, hsn, hr.trans hrt (fun _ h => h) (fun _ h => h), hmt, rfl⟩
  · obtain ⟨v, huv, hvp, hLoop, hvsp, hvout, hvsave, hvr, hvm⟩ :=
      setup u tree l.val lf ch st n node (hp.trans (if_neg hn)) hsp hi ho h12 h13 h14 h15 h16 hst hslot
    have hStep := VerifyChainLoop.loop input tree stride (w0WotsStep l.val lf ch) n st node v
      (by unfold SlotValid; decide) (by omega) (by
        intro i _ hi
        unfold w0WotsStep
        have hl := Nat.mod_lt l.val (by decide : 0 < 16)
        have hlf := Nat.mod_lt lf (by decide : 0 < 4096)
        have hch := Nat.mod_lt ch (by decide : 0 < 256)
        have hst' := Nat.mod_lt i (by decide : 0 < 256)
        simp only [BitVec.toNat_ofNat]
        omega)
      (fun i _ hi => header_next l lf ch i (by omega)) ((if_neg hn).symm ▸ hvp) hLoop
    rw [ideal_chain] at hStep
    have hpre : Steps verifyImage s 19 22 v := hsu.trans huv
    refine (SimRun.steps_then hpre hStep).then_steps_var (M := 9) ?_ |>.conseq (by omega) (by
      intro t a c hc _
      exact hc)
    rintro t a c ⟨_, ⟨htp, htSlot, htr, htm, rfl⟩, _, rfl⟩ _
    have hsp' := (htr .x2 (by decide)).trans hvsp
    have hsave := (htm spill (by decide)).trans hvsave
    obtain ⟨w, htw, hwp, hwsp, hw8, hwm, hwr⟩ := restore t htp hsp'
    have hIn := (hwr .x17 (by decide)).trans ((htr .x17 (by decide)).trans hLoop.ptr)
    have hOut := (hwr .x6 (by decide)).trans ((htr .x6 (by decide)).trans hvout)
    have hSlot' : SlotAt w input a := by simpa only [SlotAt, MachineState.getMem, hwm] using htSlot
    obtain ⟨z, hwz, hzp, hzslot, hzr, hzm⟩ := copy_run w a hwp hwsp hIn hOut hSlot'
    refine ⟨9, 9, z, le_rfl, htw.trans hwz, ?_, hzslot, ?_, ?_, ?_⟩
    · rw [hzp, hwr .x1 (by decide), htr .x1 (by decide), hvr .x1 (by decide), hr .x1 (by decide)]
    · intro j hj
      have he := hzr j hj
      by_cases h2 : j = .x2
      · subst j
        exact he.trans (hwsp.trans hsp.symm)
      by_cases h8 : j = .x8
      · subst j
        exact he.trans (hw8.trans hsave)
      have hf : j ∉ VerifyChainLoop.clobbers := fun h => by
        simp only [VerifyChainLoop.clobbers, List.mem_cons, List.mem_nil_iff, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | exact h8 rfl | exact hj (by decide)
      exact he.trans ((hwr j (by simp [h2, h8])).trans ((htr j hf).trans
        ((hvr j (by simp [h2, hj])).trans (hr j hj))))
    · intro addr ha
      apply Eq.trans (hzm addr ha)
      rw [MachineState.getMem, hwm, ← MachineState.getMem]
      apply Eq.trans (htm addr ?_) (hvm addr ha)
      intro r hr
      simp only [workRanges, List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ha _ (by simp [ranges])
      · exact ha _ (by simp [ranges])
      · have hb := ha (input.toNat, input.toNat + 48) (by simp [ranges])
        omega
    · simp only [ExecCost.add, hn, if_false, Nat.add_zero, Nat.zero_add]
      congr 1 <;> omega

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtChain
