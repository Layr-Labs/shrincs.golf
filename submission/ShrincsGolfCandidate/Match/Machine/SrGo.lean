-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.SrTopBlk
set_option debug.skipKernelTC true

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

variable {image : Image} {b : Word}

theorem far_ad (b : Word) (i : Nat) : ad (b - 80#64) (20 + i) = ad b i := by
  rw [← adAdd, show ad (b - 80#64) 20 = b from BitVec.sub_add_cancel b 80#64]


theorem toS {n p : Nat} {cl : List Reg} {s t : MachineState} (h : Stp image (b - 80#64) n (20 + p) cl s t) : Stp image b n p cl s t := ⟨h.run, h.pc.trans (far_ad b p), h.regs⟩

def GoAt (image : Image) (b : Word) : Prop := SrAt image b ∨ SrAtSign image b


theorem GoAt.atJump (hc : GoAt image b) (i : Nat) (h : i = 67 ∨ i = 82 ∨ i = 116 ∨ i = 312) :
    CodeAt image (ad (b - 80#64) (20 + i)) (bS i 1) := by
  rw [far_ad]
  rcases hc with h' | h' <;> rcases h with rfl | rfl | rfl | rfl <;>
    exact CodeAt.sub h'.search _ 1 (by decide)

theorem GoAt.atG (hc : GoAt image b) (i n : Nat) (h : i + n ≤ CODE_ms_go.length) :
    CodeAt image (ad (b - 80#64) (4 + i)) (bG i n) := by
  rw [← adAdd, show ad (b - 80#64) 4 = b - 64#64 by rw [ad, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
  rcases hc with h' | h' <;> exact CodeAt.sub h'.go i n h


private theorem j82 (hc : GoAt image b) (s : MachineState) (hpc : s.pc = ad (b - 80#64) 102) :
    ∃ t, Stp image (b - 80#64) 1 12 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kGj82 rfl (hc.atJump 82 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kGj82.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

private theorem j116 (hc : GoAt image b) (s : MachineState) (hpc : s.pc = ad (b - 80#64) 136) :
    ∃ t, Stp image (b - 80#64) 1 8 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kGj116 rfl (hc.atJump 116 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kGj116.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl




private theorem a4 (hc : GoAt image b) (s : MachineState) (hpc : s.pc = ad (b - 80#64) 8) (h0 : Ok (s.getReg .x2 + 104#64)) (h1 : Ok (s.getMem (s.getReg .x2 + 104#64) + 24#64)) :
    ∃ t, Stp image (b - 80#64) 3 (if s.getMem (s.getMem (s.getReg .x2 + 104#64) + 24#64) = 0#64 then 11 else 1) [.x5, .x9] s t ∧
      t.getReg .x9 = s.getMem (s.getReg .x2 + 104#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kGa4 rfl (hc.atG 4 3 (by decide)) s hpc (by simp only [Result.obligs, kGa4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kGa4.res, E.eval]; exact pcF (by sr_c) rfl rfl

private theorem a8 (hc : GoAt image b) (s : MachineState) (hpc : s.pc = ad (b - 80#64) 12) (h0 : Ok (s.getReg .x2 + 104#64)) (h1 : Ok (s.getMem (s.getReg .x2 + 104#64) + 24#64)) :
    ∃ t, Stp image (b - 80#64) 3 (if s.getMem (s.getMem (s.getReg .x2 + 104#64) + 24#64) = 0#64 then 15 else 2) [.x5, .x9] s t ∧
      t.getReg .x9 = s.getMem (s.getReg .x2 + 104#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kGa8 rfl (hc.atG 8 3 (by decide)) s hpc (by simp only [Result.obligs, kGa8.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kGa8.res, E.eval]; exact pcF (by sr_c) rfl rfl


private theorem b7 (hc : GoAt image b) (s : MachineState) (hpc : s.pc = ad (b - 80#64) 11) :
    ∃ t, Stp image (b - 80#64) 1 137 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kGb7 rfl (hc.atG 7 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kGb7.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

private theorem b11 (hc : GoAt image b) (s : MachineState) (hpc : s.pc = ad (b - 80#64) 15) :
    ∃ t, Stp image (b - 80#64) 1 103 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kGb11 rfl (hc.atG 11 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kGb11.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl




theorem goP (hc : GoAt image b) (s : MachineState) (hpc : s.pc = ad b 82) (h0 : Ok (s.getReg .x2 + 104#64)) (h1 : Ok (s.getMem (s.getReg .x2 + 104#64) + 24#64)) :
    ∃ t, Stp image (b - 80#64) 4 (if s.getMem (s.getMem (s.getReg .x2 + 104#64) + 24#64) = 0#64 then 15 else 2) [.x5, .x9] s t ∧ t.getReg .x9 = s.getMem (s.getReg .x2 + 104#64) ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨s1, q1, m1⟩ := j82 hc s (hpc.trans (far_ad b 82).symm)
  have e2 := q1.keep .x2
  obtain ⟨s2, q2, r9, m2⟩ := a8 hc s1 q1.pc (by rw [e2]; exact h0) (by rw [e2, m1]; exact h1)
  rw [e2, m1, m1] at q2
  exact ⟨s2, q1.trans q2 [.x5, .x9], by rw [r9, e2, m1], fun a => (m2 a).trans (m1 a)⟩

theorem goS (hc : GoAt image b) (s : MachineState) (hpc : s.pc = ad b 116) (h0 : Ok (s.getReg .x2 + 104#64)) (h1 : Ok (s.getMem (s.getReg .x2 + 104#64) + 24#64)) :
    ∃ t, Stp image (b - 80#64) 4 (if s.getMem (s.getMem (s.getReg .x2 + 104#64) + 24#64) = 0#64 then 11 else 1) [.x5, .x9] s t ∧ t.getReg .x9 = s.getMem (s.getReg .x2 + 104#64) ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨s1, q1, m1⟩ := j116 hc s (hpc.trans (far_ad b 116).symm)
  have e2 := q1.keep .x2
  obtain ⟨s2, q2, r9, m2⟩ := a4 hc s1 q1.pc (by rw [e2]; exact h0) (by rw [e2, m1]; exact h1)
  rw [e2, m1, m1] at q2
  exact ⟨s2, q1.trans q2 [.x5, .x9], by rw [r9, e2, m1], fun a => (m2 a).trans (m1 a)⟩


theorem nP (hc : GoAt image b) (s : MachineState) (hpc : s.pc = ad b 82) (h0 : Ok (s.getReg .x2 + 104#64)) (h1 : Ok (s.getMem (s.getReg .x2 + 104#64) + 24#64)) (fl : s.getMem (s.getMem (s.getReg .x2 + 104#64) + 24#64) = 0#64) :
    ∃ t, Stp image b 5 83 [.x5, .x9] s t ∧ t.getReg .x9 = s.getMem (s.getReg .x2 + 104#64) ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨s1, q1, e9, m1⟩ := goP hc s hpc h0 h1
  rw [if_pos fl] at q1
  obtain ⟨s2, q2, m2⟩ := b11 hc s1 q1.pc
  exact ⟨s2, toS (p := 83) (q1.trans q2 [.x5, .x9]), by rw [q2.keep .x9, e9], fun a => by rw [m2, m1]⟩

theorem nS (hc : GoAt image b) (s : MachineState) (hpc : s.pc = ad b 116) (h0 : Ok (s.getReg .x2 + 104#64)) (h1 : Ok (s.getMem (s.getReg .x2 + 104#64) + 24#64)) (fl : s.getMem (s.getMem (s.getReg .x2 + 104#64) + 24#64) = 0#64) :
    ∃ t, Stp image b 5 117 [.x5, .x9] s t ∧ t.getReg .x9 = s.getMem (s.getReg .x2 + 104#64) ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨s1, q1, e9, m1⟩ := goS hc s hpc h0 h1
  rw [if_pos fl] at q1
  obtain ⟨s2, q2, m2⟩ := b7 hc s1 q1.pc
  exact ⟨s2, toS (p := 117) (q1.trans q2 [.x5, .x9]), by rw [q2.keep .x9, e9], fun a => by rw [m2, m1]⟩


end ShrincsGolfCandidate.S2769.Machine.Sr.Top
