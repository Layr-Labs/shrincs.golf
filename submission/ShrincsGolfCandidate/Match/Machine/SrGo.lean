import ShrincsGolfCandidate.Match.Machine.SrTopBlk

/-!
# Tree search, part 6: the four detours of `ms_search` (`SrGo.lean`)

Words 67, 82, 116 and 312 jump to `ms_go`, 16 words before `ms_search`; it reads the flag of the table (row 0, offset 24). `ms_far` is 4 words before `ms_go`.
Positions here count from `ms_far`: `ad (b - 80#64) k` is its word `k`, and `far_ad` gives the words of `ms_search`.

* `goF`, `goP`, `goS`, `goR`: from 67, 82, 116, 312 to the branch, for any flag. Flag not 0: the program is at word 0, 2, 1, 3 of `ms_far`, with unchanged memory. For the joint search.
* `nF`, `nP`, `nS`, `nR`: the whole detour with flag 0, up to 71, 83, 117, 320.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Top

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

abbrev bG (i n : Nat) : List (BitVec 32) := (CODE_ms_go.drop i).take n

shrincs_block kGj67 := symRun {} (bS 67 1) 0x1000#64 1
shrincs_block kGj82 := symRun {} (bS 82 1) 0x1000#64 1
shrincs_block kGj116 := symRun {} (bS 116 1) 0x1000#64 1
shrincs_block kGj312 := symRun {} (bS 312 1) 0x1000#64 1
shrincs_block kGa0 := symRun {} (bG 0 2) 0x1000#64 9
shrincs_block kGa4 := symRun {} (bG 4 3) 0x1000#64 9
shrincs_block kGa8 := symRun {} (bG 8 3) 0x1000#64 9
shrincs_block kGa12 := symRun {} (bG 12 2) 0x1000#64 9
shrincs_block kGb2 := symRun {} (bG 2 2) 0x1000#64 2
shrincs_block kGb7 := symRun {} (bG 7 1) 0x1000#64 1
shrincs_block kGb11 := symRun {} (bG 11 1) 0x1000#64 1
shrincs_block kGb14 := symRun {} (bG 14 2) 0x1000#64 2

variable {M : MemPred} {image : Image} {b : Word}

theorem far_ad (b : Word) (i : Nat) : ad (b - 80#64) (20 + i) = ad b i := by
  rw [← adAdd, show ad (b - 80#64) 20 = b from BitVec.sub_add_cancel b 80#64]

theorem _root_.ShrincsGolfCandidate.S2769.Machine.Sr.SrAt.atS (hc : SrAt image b) (i n : Nat) (h : i + n ≤ CODE_ms_search.length) : CodeAt image (ad (b - 80#64) (20 + i)) (bS i n) := by
  rw [far_ad]; exact CodeAt.sub hc.search i n h
theorem _root_.ShrincsGolfCandidate.S2769.Machine.Sr.SrAt.atG (hc : SrAt image b) (i n : Nat) (h : i + n ≤ CODE_ms_go.length) : CodeAt image (ad (b - 80#64) (4 + i)) (bG i n) := by
  rw [← adAdd, show ad (b - 80#64) 4 = b - 64#64 by rw [ad, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]; exact CodeAt.sub hc.go i n h

/-- The same step, with the positions of `ms_search`. -/
theorem toS {n p : Nat} {cl : List Reg} {s t : MachineState} (h : Stp image (b - 80#64) n (20 + p) cl s t) : Stp image b n p cl s t := ⟨h.run, h.pc.trans (far_ad b p), h.regs⟩

/-- Memory-predicated version of `toS`. -/
theorem toSM {n p : Nat} {cl : List Reg} {s t : MachineState} (h : StpM M image (b - 80#64) n (20 + p) cl s t) : StpM M image b n p cl s t := ⟨h.run, h.pc.trans (far_ad b p), h.regs⟩

/-- The signer redirects word 101. All four flag detours use unchanged words. -/
def GoAt (image : Image) (b : Word) : Prop := SrAt image b ∨ SrAtSign image b

def GoAt1 (image : Image) (b : Word) (dead : Prop := True) : Prop := SrAt image b ∨ SrColdSign image b dead

theorem GoAt.to1 (hc : GoAt image b) : GoAt1 image b :=
  hc.elim Or.inl (fun h => Or.inr h.toSrColdSign)

theorem GoAt.main (hc : GoAt image b) : MainAt image b :=
  hc.elim (fun h => Or.inl h.search) (fun h => Or.inr h.search)

theorem GoAt1.main {dead : Prop} (hc : GoAt1 image b dead) : MainAt1 image b :=
  hc.elim (fun h => Or.inl (CodeAt.toCodeAt1 h.search)) (fun h => Or.inr h.search)

theorem goOfWalk {T : Tab} {δ : Nat} {dead : Prop} (hc : WalkCold image b T δ dead) : GoAt1 image b dead :=
  hc.path.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)

theorem GoAt.atJump (hc : GoAt image b) (i : Nat) (h : i = 67 ∨ i = 82 ∨ i = 116 ∨ i = 312) :
    CodeAt image (ad (b - 80#64) (20 + i)) (bS i 1) := by
  rw [far_ad]
  rcases hc with h' | h' <;> rcases h with rfl | rfl | rfl | rfl <;>
    exact CodeAt.sub h'.search _ 1 (by decide)

theorem GoAt1.atJump {dead : Prop} (hc : GoAt1 image b dead) (i : Nat) (h : i = 67 ∨ i = 82 ∨ i = 116 ∨ i = 312) :
    CodeAt image (ad (b - 80#64) (20 + i)) (bS i 1) := by
  rw [far_ad]
  rcases hc with h' | h'
  · rcases h with rfl | rfl | rfl | rfl <;> exact CodeAt.sub h'.search _ 1 (by decide)
  · rcases h with rfl | rfl | rfl | rfl <;> exact h'.search.sub _ 1 (by decide) (by decide)

theorem GoAt.atG (hc : GoAt image b) (i n : Nat) (h : i + n ≤ CODE_ms_go.length) :
    CodeAt image (ad (b - 80#64) (4 + i)) (bG i n) := by
  rw [← adAdd, show ad (b - 80#64) 4 = b - 64#64 by rw [ad, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
  rcases hc with h' | h' <;> exact CodeAt.sub h'.go i n h

theorem GoAt1.atG {dead : Prop} (hc : GoAt1 image b dead) (i n : Nat) (h : i + n ≤ CODE_ms_go.length) :
    CodeAt image (ad (b - 80#64) (4 + i)) (bG i n) := by
  rw [← adAdd, show ad (b - 80#64) 4 = b - 64#64 by rw [ad, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
  rcases hc with h' | h' <;> exact CodeAt.sub h'.go i n h

private theorem j67 {dead : Prop} (hc : GoAt1 image b dead) (s : MachineState) (hpc : s.pc = ad (b - 80#64) 87) :
    ∃ t, StpM M image (b - 80#64) 1 4 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc kGj67 rfl (hc.atJump 67 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kGj67.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

private theorem j82 {dead : Prop} (hc : GoAt1 image b dead) (s : MachineState) (hpc : s.pc = ad (b - 80#64) 102) :
    ∃ t, StpM M image (b - 80#64) 1 12 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc kGj82 rfl (hc.atJump 82 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kGj82.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

private theorem j116 {dead : Prop} (hc : GoAt1 image b dead) (s : MachineState) (hpc : s.pc = ad (b - 80#64) 136) :
    ∃ t, StpM M image (b - 80#64) 1 8 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc kGj116 rfl (hc.atJump 116 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kGj116.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

private theorem j312 {dead : Prop} (hc : GoAt1 image b dead) (s : MachineState) (hpc : s.pc = ad (b - 80#64) 332) :
    ∃ t, StpM M image (b - 80#64) 1 16 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc kGj312 rfl (hc.atJump 312 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kGj312.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

private theorem a0 {dead : Prop} (hc : GoAt1 image b dead) (s : MachineState) (hpc : s.pc = ad (b - 80#64) 4) (h0 : OkM M (s.getReg .x9 + 24#64)) :
    ∃ t, StpM M image (b - 80#64) 2 (if s.getMem (s.getReg .x9 + 24#64) = 0#64 then 6 else 0) [.x5] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc kGa0 rfl (hc.atG 0 2 (by decide)) s hpc (by simp only [Result.obligsM, kGa0.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kGa0.res, E.eval]; exact pcF (by sr_c) rfl rfl

private theorem a12 {dead : Prop} (hc : GoAt1 image b dead) (s : MachineState) (hpc : s.pc = ad (b - 80#64) 16) (h0 : OkM M (s.getReg .x9 + 24#64)) :
    ∃ t, StpM M image (b - 80#64) 2 (if s.getMem (s.getReg .x9 + 24#64) = 0#64 then 18 else 3) [.x5] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc kGa12 rfl (hc.atG 12 2 (by decide)) s hpc (by simp only [Result.obligsM, kGa12.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kGa12.res, E.eval]; exact pcF (by sr_c) rfl rfl

private theorem a4 {dead : Prop} (hc : GoAt1 image b dead) (s : MachineState) (hpc : s.pc = ad (b - 80#64) 8) (h0 : OkM M (s.getReg .x2 + 104#64)) (h1 : OkM M (s.getMem (s.getReg .x2 + 104#64) + 24#64)) :
    ∃ t, StpM M image (b - 80#64) 3 (if s.getMem (s.getMem (s.getReg .x2 + 104#64) + 24#64) = 0#64 then 11 else 1) [.x5, .x9] s t ∧
      t.getReg .x9 = s.getMem (s.getReg .x2 + 104#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc kGa4 rfl (hc.atG 4 3 (by decide)) s hpc (by simp only [Result.obligsM, kGa4.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kGa4.res, E.eval]; exact pcF (by sr_c) rfl rfl

private theorem a8 {dead : Prop} (hc : GoAt1 image b dead) (s : MachineState) (hpc : s.pc = ad (b - 80#64) 12) (h0 : OkM M (s.getReg .x2 + 104#64)) (h1 : OkM M (s.getMem (s.getReg .x2 + 104#64) + 24#64)) :
    ∃ t, StpM M image (b - 80#64) 3 (if s.getMem (s.getMem (s.getReg .x2 + 104#64) + 24#64) = 0#64 then 15 else 2) [.x5, .x9] s t ∧
      t.getReg .x9 = s.getMem (s.getReg .x2 + 104#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc kGa8 rfl (hc.atG 8 3 (by decide)) s hpc (by simp only [Result.obligsM, kGa8.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kGa8.res, E.eval]; exact pcF (by sr_c) rfl rfl

private theorem b2 {dead : Prop} (hc : GoAt1 image b dead) (s : MachineState) (hpc : s.pc = ad (b - 80#64) 6) (h0 : OkM M (s.getReg .x19 + 88#64)) :
    ∃ t, StpM M image (b - 80#64) 2 88 [] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x19 + 88#64 then s.getReg .x10 else s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc kGb2 rfl (hc.atG 2 2 (by decide)) s hpc (by simp only [Result.obligsM, kGb2.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    fun a => by simp only [SymState.toState_getMem, kGb2.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kGb2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

private theorem b7 {dead : Prop} (hc : GoAt1 image b dead) (s : MachineState) (hpc : s.pc = ad (b - 80#64) 11) :
    ∃ t, StpM M image (b - 80#64) 1 137 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc kGb7 rfl (hc.atG 7 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kGb7.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

private theorem b11 {dead : Prop} (hc : GoAt1 image b dead) (s : MachineState) (hpc : s.pc = ad (b - 80#64) 15) :
    ∃ t, StpM M image (b - 80#64) 1 103 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc kGb11 rfl (hc.atG 11 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kGb11.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

private theorem b14 {dead : Prop} (hc : GoAt1 image b dead) (s : MachineState) (hpc : s.pc = ad (b - 80#64) 18) (h0 : OkM M (s.getReg .x9 + 104#64)) :
    ∃ t, StpM M image (b - 80#64) 2 333 [.x6] s t ∧
      t.getReg .x6 = s.getMem (s.getReg .x9 + 104#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc kGb14 rfl (hc.atG 14 2 (by decide)) s hpc (by simp only [Result.obligsM, kGb14.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kGb14.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

/-- **Word 67** (`MSteps`): a pair of the first phase waits at the root. -/
theorem goFM {dead : Prop} (hc : GoAt1 image b dead) (s : MachineState) (hpc : s.pc = ad b 67) (h0 : OkM M (s.getReg .x9 + 24#64)) :
    ∃ t, StpM M image (b - 80#64) 3 (if s.getMem (s.getReg .x9 + 24#64) = 0#64 then 6 else 0) [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨s1, h1, m1⟩ := j67 (M := M) hc s (hpc.trans (far_ad b 67).symm)
  have e9 := h1.keep .x9
  obtain ⟨s2, h2, m2⟩ := a0 (M := M) hc s1 h1.pc (by rw [e9]; exact h0)
  rw [e9, m1] at h2
  exact ⟨s2, h1.trans h2 [.x5], fun a => (m2 a).trans (m1 a)⟩

/-- **Word 312** (`MSteps`): the second phase is at the root. -/
theorem goRM {dead : Prop} (hc : GoAt1 image b dead) (s : MachineState) (hpc : s.pc = ad b 312) (h0 : OkM M (s.getReg .x9 + 24#64)) :
    ∃ t, StpM M image (b - 80#64) 3 (if s.getMem (s.getReg .x9 + 24#64) = 0#64 then 18 else 3) [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨s1, h1, m1⟩ := j312 (M := M) hc s (hpc.trans (far_ad b 312).symm)
  have e9 := h1.keep .x9
  obtain ⟨s2, h2, m2⟩ := a12 (M := M) hc s1 h1.pc (by rw [e9]; exact h0)
  rw [e9, m1] at h2
  exact ⟨s2, h1.trans h2 [.x5], fun a => (m2 a).trans (m1 a)⟩

/-- **Word 82** (`MSteps`): no twin was found. -/
theorem goPM {dead : Prop} (hc : GoAt1 image b dead) (s : MachineState) (hpc : s.pc = ad b 82) (h0 : OkM M (s.getReg .x2 + 104#64)) (h1 : OkM M (s.getMem (s.getReg .x2 + 104#64) + 24#64)) :
    ∃ t, StpM M image (b - 80#64) 4 (if s.getMem (s.getMem (s.getReg .x2 + 104#64) + 24#64) = 0#64 then 15 else 2) [.x5, .x9] s t ∧ t.getReg .x9 = s.getMem (s.getReg .x2 + 104#64) ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨s1, q1, m1⟩ := j82 (M := M) hc s (hpc.trans (far_ad b 82).symm)
  have e2 := q1.keep .x2
  obtain ⟨s2, q2, r9, m2⟩ := a8 (M := M) hc s1 q1.pc (by rw [e2]; exact h0) (by rw [e2, m1]; exact h1)
  rw [e2, m1, m1] at q2
  exact ⟨s2, q1.trans q2 [.x5, .x9], by rw [r9, e2, m1], fun a => (m2 a).trans (m1 a)⟩

/-- **Word 116** (`MSteps`): the first phase is over, or a twin was found. -/
theorem goSM {dead : Prop} (hc : GoAt1 image b dead) (s : MachineState) (hpc : s.pc = ad b 116) (h0 : OkM M (s.getReg .x2 + 104#64)) (h1 : OkM M (s.getMem (s.getReg .x2 + 104#64) + 24#64)) :
    ∃ t, StpM M image (b - 80#64) 4 (if s.getMem (s.getMem (s.getReg .x2 + 104#64) + 24#64) = 0#64 then 11 else 1) [.x5, .x9] s t ∧ t.getReg .x9 = s.getMem (s.getReg .x2 + 104#64) ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨s1, q1, m1⟩ := j116 (M := M) hc s (hpc.trans (far_ad b 116).symm)
  have e2 := q1.keep .x2
  obtain ⟨s2, q2, r9, m2⟩ := a4 (M := M) hc s1 q1.pc (by rw [e2]; exact h0) (by rw [e2, m1]; exact h1)
  rw [e2, m1, m1] at q2
  exact ⟨s2, q1.trans q2 [.x5, .x9], by rw [r9, e2, m1], fun a => (m2 a).trans (m1 a)⟩

/-- **Word 67**: a pair of the first phase waits at the root. -/
theorem goF (hc : GoAt image b) (s : MachineState) (hpc : s.pc = ad b 67) (h0 : Ok (s.getReg .x9 + 24#64)) :
    ∃ t, Stp image (b - 80#64) 3 (if s.getMem (s.getReg .x9 + 24#64) = 0#64 then 6 else 0) [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, h, m⟩ := goFM (M := M_any) hc.to1 s hpc ⟨h0, trivial⟩; exact ⟨t, h.toStp, m⟩

/-- **Word 312**: the second phase is at the root. -/
theorem goR (hc : GoAt image b) (s : MachineState) (hpc : s.pc = ad b 312) (h0 : Ok (s.getReg .x9 + 24#64)) :
    ∃ t, Stp image (b - 80#64) 3 (if s.getMem (s.getReg .x9 + 24#64) = 0#64 then 18 else 3) [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, h, m⟩ := goRM (M := M_any) hc.to1 s hpc ⟨h0, trivial⟩; exact ⟨t, h.toStp, m⟩

/-- **Word 82**: no twin was found. -/
theorem goP (hc : GoAt image b) (s : MachineState) (hpc : s.pc = ad b 82) (h0 : Ok (s.getReg .x2 + 104#64)) (h1 : Ok (s.getMem (s.getReg .x2 + 104#64) + 24#64)) :
    ∃ t, Stp image (b - 80#64) 4 (if s.getMem (s.getMem (s.getReg .x2 + 104#64) + 24#64) = 0#64 then 15 else 2) [.x5, .x9] s t ∧ t.getReg .x9 = s.getMem (s.getReg .x2 + 104#64) ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, h, r⟩ := goPM (M := M_any) hc.to1 s hpc ⟨h0, trivial⟩ ⟨h1, trivial⟩; exact ⟨t, h.toStp, r⟩

/-- **Word 116**: the first phase is over, or a twin was found. -/
theorem goS (hc : GoAt image b) (s : MachineState) (hpc : s.pc = ad b 116) (h0 : Ok (s.getReg .x2 + 104#64)) (h1 : Ok (s.getMem (s.getReg .x2 + 104#64) + 24#64)) :
    ∃ t, Stp image (b - 80#64) 4 (if s.getMem (s.getMem (s.getReg .x2 + 104#64) + 24#64) = 0#64 then 11 else 1) [.x5, .x9] s t ∧ t.getReg .x9 = s.getMem (s.getReg .x2 + 104#64) ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, h, r⟩ := goSM (M := M_any) hc.to1 s hpc ⟨h0, trivial⟩ ⟨h1, trivial⟩; exact ⟨t, h.toStp, r⟩

/-! ### Flag 0 -/

theorem nFM {dead : Prop} (hc : GoAt1 image b dead) (s : MachineState) (hpc : s.pc = ad b 67) (h0 : OkM M (s.getReg .x9 + 24#64)) (fl : s.getMem (s.getReg .x9 + 24#64) = 0#64) (h1 : OkM M (s.getReg .x19 + 88#64)) (h2 : OkM M (s.getReg .x19 + 120#64)) :
    ∃ t, StpM M image b 8 71 [.x5, .x8, .x27] s t ∧ t.getReg .x8 = 2#64 ∧ t.getReg .x27 = 2#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x19 + 120#64 then s.getReg .x11 else if a = s.getReg .x19 + 88#64 then s.getReg .x10 else s.getMem a := by
  obtain ⟨s1, q1, m1⟩ := goFM (M := M) hc s hpc h0
  rw [if_pos fl] at q1
  obtain ⟨s2, q2, m2⟩ := b2 (M := M) hc s1 q1.pc (by rw [q1.keep .x19]; exact h1)
  have q12 := toSM (p := 68) (q1.trans q2 [.x5])
  obtain ⟨s3, q3, m3⟩ := tF1M (M := M) hc.main s2 q12.pc (by rw [q12.keep .x19]; exact h2)
  obtain ⟨s4, q4, e8, e27, m4⟩ := tF2M (M := M) hc.main s3 q3.pc
  refine ⟨s4, (q12.trans q3 [.x5]).trans q4 [.x5, .x8, .x27], e8, e27, fun a => ?_⟩
  rw [m4, m3, m2, m1, q12.keep .x19, q12.keep .x11, q1.keep .x19, q1.keep .x10]

theorem nPM {dead : Prop} (hc : GoAt1 image b dead) (s : MachineState) (hpc : s.pc = ad b 82) (h0 : OkM M (s.getReg .x2 + 104#64)) (h1 : OkM M (s.getMem (s.getReg .x2 + 104#64) + 24#64)) (fl : s.getMem (s.getMem (s.getReg .x2 + 104#64) + 24#64) = 0#64) :
    ∃ t, StpM M image b 5 83 [.x5, .x9] s t ∧ t.getReg .x9 = s.getMem (s.getReg .x2 + 104#64) ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨s1, q1, e9, m1⟩ := goPM (M := M) hc s hpc h0 h1
  rw [if_pos fl] at q1
  obtain ⟨s2, q2, m2⟩ := b11 (M := M) hc s1 q1.pc
  exact ⟨s2, toSM (p := 83) (q1.trans q2 [.x5, .x9]), by rw [q2.keep .x9, e9], fun a => by rw [m2, m1]⟩

theorem nSM {dead : Prop} (hc : GoAt1 image b dead) (s : MachineState) (hpc : s.pc = ad b 116) (h0 : OkM M (s.getReg .x2 + 104#64)) (h1 : OkM M (s.getMem (s.getReg .x2 + 104#64) + 24#64)) (fl : s.getMem (s.getMem (s.getReg .x2 + 104#64) + 24#64) = 0#64) :
    ∃ t, StpM M image b 5 117 [.x5, .x9] s t ∧ t.getReg .x9 = s.getMem (s.getReg .x2 + 104#64) ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨s1, q1, e9, m1⟩ := goSM (M := M) hc s hpc h0 h1
  rw [if_pos fl] at q1
  obtain ⟨s2, q2, m2⟩ := b7 (M := M) hc s1 q1.pc
  exact ⟨s2, toSM (p := 117) (q1.trans q2 [.x5, .x9]), by rw [q2.keep .x9, e9], fun a => by rw [m2, m1]⟩

theorem nRM {dead : Prop} (hc : GoAt1 image b dead) (s : MachineState) (hpc : s.pc = ad b 312) (hf : OkM M (s.getReg .x9 + 24#64)) (fl : s.getMem (s.getReg .x9 + 24#64) = 0#64) (h0 : OkM M (s.getReg .x9 + 104#64)) (h1 : OkM M (s.getReg .x9 + 120#64))
    (h2 : OkM M (BinOp.sll.eval (s.getReg .x8 <<< 1) (s.getMem (s.getReg .x9 + 104#64)) + s.getMem (s.getReg .x9 + 120#64))) :
    ∃ t, StpM M image b 12 320 [.x5, .x6, .x27] s t ∧
      t.getReg .x27 = (s.getMem (BinOp.sll.eval (s.getReg .x8 <<< 1) (s.getMem (s.getReg .x9 + 104#64)) + s.getMem (s.getReg .x9 + 120#64)) <<< 32) >>> 32 ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨s1, q1, m1⟩ := goRM (M := M) hc s hpc hf
  rw [if_pos fl] at q1
  obtain ⟨s2, q2, e6, m2⟩ := b14 (M := M) hc s1 q1.pc (by rw [q1.keep .x9]; exact h0)
  rw [q1.keep .x9, m1] at e6
  have q12 := toSM (p := 313) (q1.trans q2 [.x5, .x6])
  have hmem : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have k8 := q12.keep .x8
  have k9 := q12.keep .x9
  obtain ⟨s3, q3, e27, m3⟩ := tQ0M (M := M) hc.main s2 q12.pc (by rw [k9]; exact h1) (by rw [k8, k9, e6, hmem]; exact h2)
  rw [k8, k9, e6, hmem, hmem] at e27
  exact ⟨s3, q12.trans q3 [.x5, .x6, .x27], e27, fun a => (m3 a).trans (hmem a)⟩

theorem nF (hc : GoAt image b) (s : MachineState) (hpc : s.pc = ad b 67) (h0 : Ok (s.getReg .x9 + 24#64)) (fl : s.getMem (s.getReg .x9 + 24#64) = 0#64) (h1 : Ok (s.getReg .x19 + 88#64)) (h2 : Ok (s.getReg .x19 + 120#64)) :
    ∃ t, Stp image b 8 71 [.x5, .x8, .x27] s t ∧ t.getReg .x8 = 2#64 ∧ t.getReg .x27 = 2#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x19 + 120#64 then s.getReg .x11 else if a = s.getReg .x19 + 88#64 then s.getReg .x10 else s.getMem a := by
  obtain ⟨t, h, r⟩ := nFM (M := M_any) hc.to1 s hpc ⟨h0, trivial⟩ fl ⟨h1, trivial⟩ ⟨h2, trivial⟩; exact ⟨t, h.toStp, r⟩

theorem nP (hc : GoAt image b) (s : MachineState) (hpc : s.pc = ad b 82) (h0 : Ok (s.getReg .x2 + 104#64)) (h1 : Ok (s.getMem (s.getReg .x2 + 104#64) + 24#64)) (fl : s.getMem (s.getMem (s.getReg .x2 + 104#64) + 24#64) = 0#64) :
    ∃ t, Stp image b 5 83 [.x5, .x9] s t ∧ t.getReg .x9 = s.getMem (s.getReg .x2 + 104#64) ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, h, r⟩ := nPM (M := M_any) hc.to1 s hpc ⟨h0, trivial⟩ ⟨h1, trivial⟩ fl; exact ⟨t, h.toStp, r⟩

theorem nS (hc : GoAt image b) (s : MachineState) (hpc : s.pc = ad b 116) (h0 : Ok (s.getReg .x2 + 104#64)) (h1 : Ok (s.getMem (s.getReg .x2 + 104#64) + 24#64)) (fl : s.getMem (s.getMem (s.getReg .x2 + 104#64) + 24#64) = 0#64) :
    ∃ t, Stp image b 5 117 [.x5, .x9] s t ∧ t.getReg .x9 = s.getMem (s.getReg .x2 + 104#64) ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, h, r⟩ := nSM (M := M_any) hc.to1 s hpc ⟨h0, trivial⟩ ⟨h1, trivial⟩ fl; exact ⟨t, h.toStp, r⟩

theorem nR (hc : GoAt image b) (s : MachineState) (hpc : s.pc = ad b 312) (hf : Ok (s.getReg .x9 + 24#64)) (fl : s.getMem (s.getReg .x9 + 24#64) = 0#64) (h0 : Ok (s.getReg .x9 + 104#64)) (h1 : Ok (s.getReg .x9 + 120#64))
    (h2 : Ok (BinOp.sll.eval (s.getReg .x8 <<< 1) (s.getMem (s.getReg .x9 + 104#64)) + s.getMem (s.getReg .x9 + 120#64))) :
    ∃ t, Stp image b 12 320 [.x5, .x6, .x27] s t ∧
      t.getReg .x27 = (s.getMem (BinOp.sll.eval (s.getReg .x8 <<< 1) (s.getMem (s.getReg .x9 + 104#64)) + s.getMem (s.getReg .x9 + 120#64)) <<< 32) >>> 32 ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, h, r⟩ := nRM (M := M_any) hc.to1 s hpc ⟨hf, trivial⟩ fl ⟨h0, trivial⟩ ⟨h1, trivial⟩ ⟨h2, trivial⟩; exact ⟨t, h.toStp, r⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.Top
