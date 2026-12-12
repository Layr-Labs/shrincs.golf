import ShrincsGolfCandidate.Match.Machine.SrTop
import ShrincsGolfCandidate.Match.Machine.SrCall
import ShrincsGolfCandidate.Match.Machine.SrBatchUBlk
import ShrincsGolfCandidate.Match.Machine.ImgSign

/-! # Tree search, part 6: straight-line blocks (`SrTopBlk.lean`) -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Top

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

abbrev bS (i n : Nat) : List (BitVec 32) := (CODE_ms_search.drop i).take n
abbrev bSg (i n : Nat) : List (BitVec 32) := (CODE_SG_ms_search.drop i).take n

shrincs_block kE2 := symRun {} (bSg 6 6) 0x1000#64 6
shrincs_block kZ1 := symRun {} (bSg 12 3) 0x1000#64 9
shrincs_block kZ2 := symRun {} (bSg 15 2) 0x1000#64 2
shrincs_block kL := symRun {} (bS 39 3) 0x1000#64 3
shrincs_block kF1 := symRun {} (bS 69 1) 0x1000#64 1
shrincs_block kF2 := symRun {} (bS 70 2) 0x1000#64 2
shrincs_block kV := symRun {} (bS 72 1) 0x1000#64 9
shrincs_block kV2 := symRun {} (bS 73 2) 0x1000#64 2
shrincs_block kR := symRun {} (bS 75 3) 0x1000#64 3
shrincs_block kR2 := symRun {} (bS 79 1) 0x1000#64 9
shrincs_block kN := symRun {} (bS 80 3) 0x1000#64 9
shrincs_block kP0 := symRun {} (bS 84 2) 0x1000#64 2
shrincs_block kPV := symRun {} (bS 86 1) 0x1000#64 9
shrincs_block kPV2 := symRun {} (bS 87 2) 0x1000#64 2
shrincs_block kP1 := symRun {} (bS 90 8) 0x1000#64 8
shrincs_block kP2 := symRun {} (bS 98 4) 0x1000#64 9
shrincs_block kP3 := symRun { noAlias := true } (bS 102 6) 0x1000#64 6
shrincs_block kPN := symRun {} (bS 108 3) 0x1000#64 9
shrincs_block kPE := symRun {} (bS 111 2) 0x1000#64 2
shrincs_block kS := symRun {} (bS 114 1) 0x1000#64 1
shrincs_block kD := symRun {} (bS 115 1) 0x1000#64 9
shrincs_block kD2 := symRun {} (bS 116 3) 0x1000#64 3
shrincs_block kM := symRun {} (bS 284 3) 0x1000#64 9
shrincs_block kM2 := symRun {} (bS 287 5) 0x1000#64 9
shrincs_block kQ0 := symRun {} (bS 293 5) 0x1000#64 7
shrincs_block kQ1 := symRun {} (bS 298 2) 0x1000#64 9
shrincs_block kQ2 := symRun {} (bS 300 2) 0x1000#64 2
shrincs_block kQ3a := symRun {} (bS 303 2) 0x1000#64 2
shrincs_block kQ3b := symRun {} (bS 306 1) 0x1000#64 1
shrincs_block kQ4 := symRun {} (bS 307 3) 0x1000#64 3
shrincs_block kQ5 := symRun {} (bS 310 2) 0x1000#64 9
shrincs_block kQ6 := symRun {} (bS 312 1) 0x1000#64 1

variable {image : Image} {b : Word}

theorem tE2 {p : Nat} (hc : CodeAt image (ad b p) (bSg 6 6)) (s : MachineState) (hpc : s.pc = ad b p) (h0 : Ok (s.getReg .x10)) (h1 : Ok (s.getReg .x10 + 8#64)) (h2 : Ok (s.getReg .x10 + 16#64)) :
    ∃ t, Stp image b 6 (p + 6) [.x5, .x6, .x20, .x21, .x22, .x23] s t ∧
      t.getReg .x20 = s.getMem (s.getReg .x10) ∧
      t.getReg .x21 = s.getMem (s.getReg .x10 + 8#64) ∧
      t.getReg .x23 = s.getMem (s.getReg .x10 + 16#64) ∧
      t.getReg .x22 = 0x110000#64 ∧
      t.getReg .x5 = 0x110000#64 ∧
      t.getReg .x6 = 0x132000#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kE2 rfl hc s hpc (by simp only [Result.obligs, kE2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kE2.res, E.eval]
  exact (bv_reloc_eq (ad b p) 4120#64 24#64 rfl).trans (by unfold ad; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2)

theorem tZ1 {p : Nat} (hc : CodeAt image (ad b p) (bSg 12 3)) (s : MachineState) (hpc : s.pc = ad b p) (h0 : Ok (s.getReg .x5)) :
    ∃ t, Stp image b 3 (if (s.getReg .x5 + 8#64).toNat < (s.getReg .x6).toNat then p else p + 3) [.x5] s t ∧
      t.getReg .x5 = s.getReg .x5 + 8#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x5 then 0#64 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kZ1 rfl hc s hpc (by simp only [Result.obligs, kZ1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), fun a => by simp only [SymState.toState_getMem, kZ1.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  simp only [SymState.toState_pc, kZ1.res, E.eval, CmpOp.eval, BinOp.eval, BitVec.ult, decide_eq_true_eq]
  by_cases hlt : (s.getReg .x5 + 8#64).toNat < (s.getReg .x6).toNat
  · simp only [hlt, ↓reduceIte]
    exact (bv_reloc_eq (ad b p) 4096#64 0#64 rfl).trans (BitVec.add_zero _)
  · simp only [hlt, ↓reduceIte]
    exact (bv_reloc_eq (ad b p) 4108#64 12#64 rfl).trans (by unfold ad; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2)

theorem tZ2 {p : Nat} (hc : CodeAt image (ad b p) (bSg 15 2)) (s : MachineState) (hpc : s.pc = ad b p) :
    ∃ t, Stp image b 2 (p + 2) [.x5, .x6] s t ∧
      t.getReg .x5 = 0x5f0000#64 ∧
      t.getReg .x6 = 0xe10000#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kZ2 rfl hc s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kZ2.res, E.eval]
  exact (bv_reloc_eq (ad b p) 4104#64 8#64 rfl).trans (by unfold ad; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2)

theorem tL (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 39) :
    ∃ t, Stp image b 3 48 [.x8, .x24] s t ∧
      t.getReg .x8 = 1#64 ∧
      t.getReg .x24 = s.getReg .x22 + 32#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kL rfl (hc.sub 39 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kL.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

/-- Word 68 is a detour (`SrGo`); 69 and 70 are also entries of the joint search. -/
theorem tF1 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 69) (h0 : Ok (s.getReg .x19 + 120#64)) :
    ∃ t, Stp image b 1 70 [] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x19 + 120#64 then s.getReg .x11 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kF1 rfl (hc.sub 69 1 (by decide)) s hpc (by simp only [Result.obligs, kF1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    fun a => by simp only [SymState.toState_getMem, kF1.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kF1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tF2 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 70) :
    ∃ t, Stp image b 2 72 [.x8, .x27] s t ∧
      t.getReg .x8 = 2#64 ∧
      t.getReg .x27 = 2#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kF2 rfl (hc.sub 70 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kF2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tV (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 72) :
    ∃ t, Stp image b 1 (if s.getReg .x8 = s.getReg .x27 then 73 else 75) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kV rfl (hc.sub 72 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kV.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem tV2 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 73) :
    ∃ t, Stp image b 2 75 [.x9, .x27] s t ∧
      t.getReg .x27 = s.getReg .x27 <<< 1 ∧
      t.getReg .x9 = s.getReg .x9 + 64#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kV2 rfl (hc.sub 73 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kV2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tR (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 75) (h0 : Ok (s.getReg .x22 + s.getReg .x8 <<< 5)) :
    ∃ t, Stp image b 3 78 [.x5, .x25] s t ∧
      t.getReg .x25 = s.getMem (s.getReg .x22 + s.getReg .x8 <<< 5) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kR rfl (hc.sub 75 3 (by decide)) s hpc (by simp only [Result.obligs, kR.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kR.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tR2 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 79) :
    ∃ t, Stp image b 1 (if s.getReg .x17 = 0#64 then 80 else 113) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kR2 rfl (hc.sub 79 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kR2.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem tN (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 80) :
    ∃ t, Stp image b 3 (if (s.getReg .x8 + 1#64).toNat < (s.getReg .x20 <<< 1).toNat then 72 else 83) [.x5, .x8] s t ∧
      t.getReg .x8 = s.getReg .x8 + 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kN rfl (hc.sub 80 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kN.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem tP0 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 84) :
    ∃ t, Stp image b 2 86 [.x8, .x27] s t ∧
      t.getReg .x8 = 2#64 ∧
      t.getReg .x27 = 2#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kP0 rfl (hc.sub 84 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kP0.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tPV (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 86) :
    ∃ t, Stp image b 1 (if s.getReg .x8 = s.getReg .x27 then 87 else 89) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kPV rfl (hc.sub 86 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kPV.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem tPV2 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 87) :
    ∃ t, Stp image b 2 89 [.x9, .x27] s t ∧
      t.getReg .x27 = s.getReg .x27 <<< 1 ∧
      t.getReg .x9 = s.getReg .x9 + 64#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kPV2 rfl (hc.sub 87 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kPV2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem ok_add18_av2 {a : Word} (h : accessValid (a + 16#64) 8 = true) : accessValid (a + 18#64) 2 = true := by
  rw [show a + 18#64 = (a + 16#64) + 2#64 by rw [BitVec.add_assoc]; rfl]
  exact ok_to_av2_add h (Or.inl rfl)

theorem tP1 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 90) (h0 : Ok ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) (h1 : Ok (s.getReg .x13 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) * 24#64)) (h2 : Ok ((s.getReg .x13 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) * 24#64) + 8#64)) :
    ∃ t, Steps image s 8 11 t ∧ t.pc = ad b 98 ∧ RegsPreserved [.x5, .x7, .x14, .x15, .x28, .x31] s t ∧
      t.getReg .x31 = (s.getReg .x19 + s.getReg .x8 <<< 5) ∧
      t.getReg .x28 = (s.getReg .x13 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) * 24#64) ∧
      t.getReg .x14 = s.getMem (s.getReg .x13 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) * 24#64) ∧
      t.getReg .x15 = s.getMem ((s.getReg .x13 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) * 24#64) + 8#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_reloc kP1 rfl (hc.sub 90 8 (by decide)) s hpc (by simp only [Result.obligs, kP1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]; exact ⟨h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _,
    (rfl), (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kP1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tP2 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 98) (h0 : Ok (s.getReg .x31)) (h1 : Ok (s.getReg .x31 + 8#64)) (h2 : Ok (s.getReg .x31 + 16#64)) :
    ∃ t, Stp image b 4 (if (s.getReg .x8).toNat < (s.getReg .x20).toNat then 102 else 108) [] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x31 + 16#64 then 0#64 else if a = s.getReg .x31 + 8#64 then s.getReg .x15 else if a = s.getReg .x31 then s.getReg .x14 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kP2 rfl (hc.sub 98 4 (by decide)) s hpc (by simp only [Result.obligs, kP2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    fun a => by simp only [SymState.toState_getMem, kP2.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kP2.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem tP3 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 102) (h0 : Ok (s.getReg .x19 + s.getReg .x8 <<< 6 + 24#64)) (h1 : Ok (s.getReg .x19 + s.getReg .x8 <<< 6 + 56#64)) (h2 : Ok (s.getReg .x28 + 16#64)) (hne : s.getReg .x28 + 16#64 ≠ s.getReg .x19 + s.getReg .x8 <<< 6 + 24#64) :
    ∃ t, Stp image b 6 108 [.x5, .x6] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x19 + s.getReg .x8 <<< 6 + 56#64 then (s.getMem (s.getReg .x28 + 16#64) <<< 32) >>> 48 else if a = s.getReg .x19 + s.getReg .x8 <<< 6 + 24#64 then (s.getMem (s.getReg .x28 + 16#64) <<< 48) >>> 48 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kP3 rfl (hc.sub 102 6 (by decide)) s hpc (by simp only [Result.obligs, kP3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h1, hne, ok_add18_av2 h2, h0, ok_sub16_align8 h2, ok_to_av2 h2⟩), ?_, SymState.regsPreserved rfl s _⟩,
    fun a => by simp only [SymState.toState_getMem, kP3.res, memEval, Addr.eval, E.eval, BitVec.add_zero, unop_hu0_eq, unop_hu2_eq] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kP3.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tPN (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 108) :
    ∃ t, Stp image b 3 (if (s.getReg .x8 + 1#64).toNat < (s.getReg .x20 <<< 1).toNat then 86 else 111) [.x5, .x8] s t ∧
      t.getReg .x8 = s.getReg .x8 + 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kPN rfl (hc.sub 108 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kPN.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem tPE (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 111) :
    ∃ t, Stp image b 2 323 [.x10] s t ∧
      t.getReg .x10 = 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kPE rfl (hc.sub 111 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kPE.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tS (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 114) :
    ∃ t, Stp image b 1 115 [.x8] s t ∧
      t.getReg .x8 = 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kS rfl (hc.sub 114 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kS.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tD (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 115) :
    ∃ t, Stp image b 1 (if (s.getReg .x8).toNat < (s.getReg .x20).toNat then 116 else 119) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kD rfl (hc.sub 115 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kD.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem tD2 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 116) :
    ∃ t, Stp image b 3 115 [.x8, .x9] s t ∧
      t.getReg .x8 = s.getReg .x8 <<< 1 ∧
      t.getReg .x9 = s.getReg .x9 + 64#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kD2 rfl (hc.sub 116 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kD2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tM (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 284) :
    ∃ t, Stp image b 3 (if s.getReg .x8 &&& 1#64 = 0#64 then 115 else 287) [.x5, .x8] s t ∧
      t.getReg .x8 = s.getReg .x8 + 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kM rfl (hc.sub 284 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kM.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem tM2 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 287) :
    ∃ t, Stp image b 5 (if (s.getReg .x8 + 18446744073709551615#64) >>> 1 = 1#64 then 292 else 135) [.x5, .x8, .x9] s t ∧
      t.getReg .x8 = (s.getReg .x8 + 18446744073709551615#64) >>> 1 ∧
      t.getReg .x9 = s.getReg .x9 + 18446744073709551552#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kM2 rfl (hc.sub 287 5 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kM2.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem tQ0 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 293) (h1 : Ok (s.getReg .x9 + 120#64)) (h2 : Ok (BinOp.sll.eval (s.getReg .x8 <<< 1) (s.getReg .x6) + s.getMem (s.getReg .x9 + 120#64))) :
    ∃ t, Stp image b 5 298 [.x5, .x6, .x27] s t ∧
      t.getReg .x27 = (s.getMem (BinOp.sll.eval (s.getReg .x8 <<< 1) (s.getReg .x6) + s.getMem (s.getReg .x9 + 120#64)) <<< 32) >>> 32 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kQ0 rfl (hc.sub 293 5 (by decide)) s hpc (by simp only [Result.obligs, kQ0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨ok_align8 h2, ok_to_av4 h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    by simp only [SymState.toState_getReg, kQ0.res, RegFile.get, E.eval, unop_wu0_eq, BitVec.add_zero]; rfl, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kQ0.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tQ1 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 298) :
    ∃ t, Stp image b 2 (if s.getReg .x27 = 0#64 then 323 else 300) [.x10] s t ∧
      t.getReg .x10 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kQ1 rfl (hc.sub 298 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kQ1.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem tQ2 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 300) :
    ∃ t, Stp image b 2 302 [.x10, .x11] s t ∧
      t.getReg .x10 = s.getReg .x27 + 18446744073709551615#64 ∧
      t.getReg .x11 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kQ2 rfl (hc.sub 300 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kQ2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tQ3 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 303) (h0 : Ok (s.getReg .x10)) (h1 : Ok (s.getReg .x9 + 88#64)) (h2 : Ok (s.getReg .x9 + 104#64)) (h3 : Ok (s.getReg .x9 + 120#64)) (h4 : Ok ((BinOp.sll.eval 3#64 (s.getMem (s.getReg .x9 + 104#64)) + s.getMem (s.getReg .x9 + 120#64) + (s.getMem (s.getReg .x10) &&& s.getMem (s.getReg .x9 + 88#64)) <<< 3))) :
    ∃ t, Stp image b 14 307 [.x5, .x6, .x11, .x29, .x30, .x31] s t ∧
      t.getReg .x5 = (s.getMem (BinOp.sll.eval 3#64 (s.getMem (s.getReg .x9 + 104#64)) + s.getMem (s.getReg .x9 + 120#64) + (s.getMem (s.getReg .x10) &&& s.getMem (s.getReg .x9 + 88#64)) <<< 3) <<< 32) >>> 32 ∧
      t.getReg .x11 = (s.getMem (BinOp.sll.eval 3#64 (s.getMem (s.getReg .x9 + 104#64)) + s.getMem (s.getReg .x9 + 120#64) + (s.getMem (s.getReg .x10) &&& s.getMem (s.getReg .x9 + 88#64)) <<< 3) <<< 32) >>> 32 + 18446744073709551615#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  have r1 := symRun_reloc kQ3a rfl (hc.sub 303 2 (by decide)) s hpc (by simp only [Result.obligs, kQ3a.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact h1)
  have p1 : kQ3a.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 303) - 0x1000#64) = ad b 305 := by
    dsimp only [kQ3a.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  rw [p1] at r1
  set s1 := kQ3a.res.st.toState s (ad b 305) with hs1
  have g1 : RegsPreserved [.x5, .x31] s s1 := SymState.regsPreserved rfl s _
  have m1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have s1_5 : s1.getReg .x5 = 3#64 := rfl
  have s1_31 : s1.getReg .x31 = s.getMem (s.getReg .x9 + 88#64) := rfl
  have q1 : s1.pc = ad b 305 := rfl
  obtain ⟨s2, r2, p2, r2_29, g2, m2⟩ := call29 hc (i := 305) (k := 313) rfl rfl rfl s1 q1
  have g12 : RegsPreserved [.x5, .x29, .x31] s s2 := g1.trans g2 (by decide) (by decide)
  have m12 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have s2_5 : s2.getReg .x5 = 3#64 := (g2 .x5 (by decide)).trans s1_5
  have s2_31 : s2.getReg .x31 = s.getMem (s.getReg .x9 + 88#64) := (g2 .x31 (by decide)).trans s1_31
  have s2_9 : s2.getReg .x9 = s.getReg .x9 := g12 .x9 (by decide)
  have s2_10 : s2.getReg .x10 = s.getReg .x10 := g12 .x10 (by decide)
  obtain ⟨s3, r3, p3, g3, s3_5, _, _, m3⟩ := msBucket_spec hc s2 p2
    (by rw [s2_5, s2_9, s2_10, s2_31, m12, m12, m12]; exact h4)
    (by rw [s2_9]; exact h3) (by rw [s2_9]; exact h2) (by rw [s2_10]; exact h0)
  rw [r2_29, hc.even] at p3
  rw [s2_5, s2_9, s2_10, s2_31, m12, m12, m12, m12] at s3_5
  have r4 := symRun_reloc kQ3b rfl (hc.sub 306 1 (by decide)) s3 p3 (by trivial)
  have p4 : kQ3b.res.pc.eval s3 + (b + BitVec.ofNat 64 (4 * 306) - 0x1000#64) = ad b 307 := by
    dsimp only [kQ3b.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  rw [p4] at r4
  set t := kQ3b.res.st.toState s3 (ad b 307)
  have g4 : RegsPreserved [.x11] s3 t := SymState.regsPreserved rfl s3 _
  have m4 : ∀ a, t.getMem a = s3.getMem a := SymState.memEq_of_nil rfl s3 _
  have g123 : RegsPreserved [.x5, .x6, .x29, .x30, .x31] s s3 := g12.trans g3 (by decide) (by decide)
  have t5 : t.getReg .x5 = s3.getReg .x5 := g4 .x5 (by decide)
  have t11 : t.getReg .x11 = s3.getReg .x5 + 18446744073709551615#64 := rfl
  exact ⟨t, ⟨((r1.trans r2).trans r3).trans r4, rfl, g123.trans g4 (by decide) (by decide)⟩,
    t5.trans s3_5, t11.trans (congrArg (· + 18446744073709551615#64) s3_5), fun a => (m4 a).trans ((m3 a).trans (m12 a))⟩

theorem tQ4 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 307) (h0 : Ok (s.getReg .x19 + 120#64)) (h1 : Ok (s.getReg .x19 + 88#64)) :
    ∃ t, Stp image b 3 310 [.x6] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x19 + 88#64 then s.getReg .x27 + 18446744073709551615#64 else if a = s.getReg .x19 + 120#64 then s.getReg .x11 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kQ4 rfl (hc.sub 307 3 (by decide)) s hpc (by simp only [Result.obligs, kQ4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    fun a => by simp only [SymState.toState_getMem, kQ4.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kQ4.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tQ5 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 310) (h0 : Ok (s.getReg .x10 + 16#64)) :
    ∃ t, Stp image b 2 (if s.getReg .x5 = 0#64 then 298 else 312) [.x27] s t ∧
      t.getReg .x27 = s.getMem (s.getReg .x10 + 16#64) >>> 48 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kQ5 rfl (hc.sub 310 2 (by decide)) s hpc (by simp only [Result.obligs, kQ5.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨ok_sub16_align8 h0, ok_add22_av2 h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    by simp only [SymState.toState_getReg, kQ5.res, RegFile.get, E.eval, unop_hu6_eq]; rfl, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kQ5.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem tQ6 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 312) :
    ∃ t, Stp image b 1 83 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kQ6 rfl (hc.sub 312 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kQ6.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

/-! ### The exit, as the rest of the proof sees it -/

/-- The exit: from word 323 back to the caller, in `q` steps. -/
def Leave (image : Image) (b : Word) (q : Nat) : Prop :=
  ∀ (s : MachineState), s.pc = ad b 323 → Ok (s.getReg .x2) → Ok (s.getReg .x2 + 8#64) → Ok (s.getReg .x2 + 16#64) → Ok (s.getReg .x2 + 24#64) → Ok (s.getReg .x2 + 32#64) → Ok (s.getReg .x2 + 40#64) → Ok (s.getReg .x2 + 48#64) → Ok (s.getReg .x2 + 56#64) → Ok (s.getReg .x2 + 64#64) → Ok (s.getReg .x2 + 72#64) → Ok (s.getReg .x2 + 80#64) → Ok (s.getReg .x2 + 88#64) → Ok (s.getReg .x2 + 96#64) →
    ∃ t, Steps image s q q t ∧ t.pc = s.getMem (s.getReg .x2) &&& ~~~1#64 ∧
      RegsPreserved (.x5 :: [.x2, .x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]) s t ∧
      t.getReg .x8 = s.getMem (s.getReg .x2 + 8#64) ∧
      t.getReg .x9 = s.getMem (s.getReg .x2 + 16#64) ∧
      t.getReg .x18 = s.getMem (s.getReg .x2 + 24#64) ∧
      t.getReg .x19 = s.getMem (s.getReg .x2 + 32#64) ∧
      t.getReg .x20 = s.getMem (s.getReg .x2 + 40#64) ∧
      t.getReg .x21 = s.getMem (s.getReg .x2 + 48#64) ∧
      t.getReg .x22 = s.getMem (s.getReg .x2 + 56#64) ∧
      t.getReg .x23 = s.getMem (s.getReg .x2 + 64#64) ∧
      t.getReg .x24 = s.getMem (s.getReg .x2 + 72#64) ∧
      t.getReg .x25 = s.getMem (s.getReg .x2 + 80#64) ∧
      t.getReg .x26 = s.getMem (s.getReg .x2 + 88#64) ∧
      t.getReg .x27 = s.getMem (s.getReg .x2 + 96#64) ∧
      t.getReg .x2 = s.getReg .x2 + 144#64 ∧
      ∀ a, t.getMem a = s.getMem a

end ShrincsGolfCandidate.S2769.Machine.Sr.Top
