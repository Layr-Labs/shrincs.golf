import ShrincsGolfCandidate.Match.Machine.SrBase

/-! # Tree search: straight-line blocks of the sort in `ms_twins` -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000

abbrev ss (i n : Nat) : List (BitVec 32) := (CODE_sort.drop i).take n

shrincs_block bA := symRun {} (ss 0 2) 0x1000#64 9
shrincs_block bB := symRun {} (ss 2 2) 0x1000#64 2
shrincs_block bF := symRun {} (ss 4 4) 0x1000#64 9
shrincs_block bG := symRun {} (ss 8 1) 0x1000#64 1
shrincs_block bP := symRun {} (ss 9 1) 0x1000#64 9
shrincs_block bP2 := symRun {} (ss 10 1) 0x1000#64 1
shrincs_block bR1 := symRun {} (ss 11 2) 0x1000#64 9
shrincs_block bR2 := symRun {} (ss 13 1) 0x1000#64 1
shrincs_block bR3 := symRun {} (ss 14 2) 0x1000#64 9
shrincs_block bR4 := symRun {} (ss 16 1) 0x1000#64 1
shrincs_block bR5 := symRun {} (ss 17 7) 0x1000#64 7
shrincs_block bS1 := symRun {} (ss 24 3) 0x1000#64 9
shrincs_block bS2 := symRun {} (ss 27 1) 0x1000#64 9
shrincs_block bS3 := symRun {} (ss 28 3) 0x1000#64 9
shrincs_block bS4 := symRun {} (ss 31 1) 0x1000#64 9
shrincs_block bS5 := symRun {} (ss 32 3) 0x1000#64 9
shrincs_block bL := symRun {} (ss 35 3) 0x1000#64 3
shrincs_block bQ := symRun {} (ss 40 2) 0x1000#64 9
shrincs_block bRt := symRun {} (ss 38 4) 0x1000#64 9
shrincs_block bE := symRun {} (ss 42 1) 0x1000#64 9
shrincs_block bW := symRun {} (ss 43 5) 0x1000#64 5
shrincs_block bT0 := symRun {} (ss 48 5) 0x1000#64 5
shrincs_block bT1 := symRun {} (ss 53 1) 0x1000#64 9
shrincs_block bT2 := symRun {} (ss 54 6) 0x1000#64 9
shrincs_block bT3 := symRun {} (ss 60 3) 0x1000#64 9
shrincs_block bT4 := symRun { noAlias := true } (ss 63 8) 0x1000#64 8

variable {image : Image} {b : Word}

/-- `t` follows `s` after `n` cycles at instruction `p`; only the registers `cl` changed. -/
structure Stp (image : Image) (b : Word) (n p : Nat) (cl : List Reg) (s t : MachineState) : Prop where
  run : Steps image s n n t
  pc : t.pc = ad b p
  regs : RegsPreserved cl s t

/-- `t` follows `s` after `n` steps and `c` cycles at instruction `p`; only the registers `cl` changed. -/
structure StpC (image : Image) (b : Word) (n c p : Nat) (cl : List Reg) (s t : MachineState) : Prop where
  run : Steps image s n c t
  pc : t.pc = ad b p
  regs : RegsPreserved cl s t

theorem StpC.keep {n c p : Nat} {cl : List Reg} {s t : MachineState} (h : StpC image b n c p cl s t) (r : Reg) (hr : r ∉ cl := by decide) :
    t.getReg r = s.getReg r := h.regs r hr

theorem StpC.trans {n1 c1 n2 c2 p q : Nat} {cl1 cl2 : List Reg} {s t u : MachineState}
    (h1 : StpC image b n1 c1 p cl1 s t) (h2 : StpC image b n2 c2 q cl2 t u) (cl : List Reg)
    (s1 : ∀ r ∈ cl1, r ∈ cl := by decide) (s2 : ∀ r ∈ cl2, r ∈ cl := by decide) :
    StpC image b (n1 + n2) (c1 + c2) q cl s u :=
  ⟨h1.run.trans h2.run, h2.pc, h1.regs.trans h2.regs s1 s2⟩

theorem StpC.transStp {n1 c1 n2 p q : Nat} {cl1 cl2 : List Reg} {s t u : MachineState}
    (h1 : StpC image b n1 c1 p cl1 s t) (h2 : Stp image b n2 q cl2 t u) (cl : List Reg)
    (s1 : ∀ r ∈ cl1, r ∈ cl := by decide) (s2 : ∀ r ∈ cl2, r ∈ cl := by decide) :
    StpC image b (n1 + n2) (c1 + n2) q cl s u :=
  ⟨h1.run.trans h2.run, h2.pc, h1.regs.trans h2.regs s1 s2⟩

theorem Stp.transStpC {n1 n2 c2 p q : Nat} {cl1 cl2 : List Reg} {s t u : MachineState}
    (h1 : Stp image b n1 p cl1 s t) (h2 : StpC image b n2 c2 q cl2 t u) (cl : List Reg)
    (s1 : ∀ r ∈ cl1, r ∈ cl := by decide) (s2 : ∀ r ∈ cl2, r ∈ cl := by decide) :
    StpC image b (n1 + n2) (n1 + c2) q cl s u :=
  ⟨h1.run.trans h2.run, h2.pc, h1.regs.trans h2.regs s1 s2⟩

theorem Stp.toStpC {n p : Nat} {cl : List Reg} {s t : MachineState} (h : Stp image b n p cl s t) :
    StpC image b n n p cl s t :=
  ⟨h.run, h.pc, h.regs⟩

/-- The address is a word of memory. -/
abbrev Ok (a : Word) : Prop := accessValid a 8 = true

theorem pcT {b off x y : Word} {c : Bool} {P : Prop} [Decidable P] {p q : Nat} (h : c = true ↔ P) (hx : off + (x - 0x1000#64) = BitVec.ofNat 64 (4 * p))
    (hy : off + (y - 0x1000#64) = BitVec.ofNat 64 (4 * q)) : (if c = true then x else y) + (b + off - 0x1000#64) = ad b (if P then p else q) := by
  by_cases hp : P
  · rw [if_pos (h.mpr hp), if_pos hp]; exact bv_reloc_off _ _ _ _ hx
  · rw [if_neg (fun e => hp (h.mp e)), if_neg hp]; exact bv_reloc_off _ _ _ _ hy

theorem pcF {b off x y : Word} {c : Bool} {P : Prop} [Decidable P] {p q : Nat} (h : c = true ↔ ¬ P) (hx : off + (x - 0x1000#64) = BitVec.ofNat 64 (4 * q))
    (hy : off + (y - 0x1000#64) = BitVec.ofNat 64 (4 * p)) : (if c = true then x else y) + (b + off - 0x1000#64) = ad b (if P then p else q) := by
  by_cases hp : P
  · rw [if_neg (fun e => h.mp e hp), if_pos hp]; exact bv_reloc_off _ _ _ _ hy
  · rw [if_pos (h.mpr hp), if_neg hp]; exact bv_reloc_off _ _ _ _ hx

theorem cU (x y : Word) : x.ult y = true ↔ x.toNat < y.toNat := by simp [BitVec.ult]
theorem cV (x y : Word) : (!x.ult y) = true ↔ ¬ x.toNat < y.toNat := by simp [BitVec.ult]
theorem cE (x y : Word) : (x == y) = true ↔ x = y := by simp
theorem cN (x y : Word) : (x != y) = true ↔ ¬ x = y := by simp
macro "sr_c" : tactic => `(tactic| first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)

theorem sA (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 0) :
    ∃ t, Stp image b 2 (if s.getReg .x25 <<< 3 = 0#64 then 71 else 2) [.x12] s t ∧
      t.getReg .x12 = s.getReg .x25 <<< 3 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bA rfl (CodeAt.sub hc 0 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bA.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem sB (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 2) :
    ∃ t, Stp image b 2 4 [.x5, .x6] s t ∧
      t.getReg .x5 = s.getReg .x10 ∧
      t.getReg .x6 = s.getReg .x10 + s.getReg .x12 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bB rfl (CodeAt.sub hc 2 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bB.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sF (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 4) (h : Ok (s.getReg .x5)) :
    ∃ t, Stp image b 4 (if (s.getReg .x5 + 8#64).toNat < (s.getReg .x6).toNat then 4 else 8) [.x5, .x13] s t ∧
      t.getReg .x5 = s.getReg .x5 + 8#64 ∧
      t.getReg .x13 = s.getReg .x13 + 24#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x5 then s.getReg .x13 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bF rfl (CodeAt.sub hc 4 4 (by decide)) s hpc (by simp only [Result.obligs, bF.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact h), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), fun a => by simp only [SymState.toState_getMem, bF.res, memEval, Addr.eval, E.eval, BitVec.add_zero]⟩
  rw [SymState.toState_pc]; dsimp only [bF.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem sG (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 8) :
    ∃ t, Stp image b 1 9 [.x14] s t ∧
      t.getReg .x14 = 8#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bG rfl (CodeAt.sub hc 8 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bG.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sP (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 9) :
    ∃ t, Stp image b 1 (if (s.getReg .x14).toNat < (s.getReg .x12).toNat then 10 else 48) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bP rfl (CodeAt.sub hc 9 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bP.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem sP2 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 10) :
    ∃ t, Stp image b 1 11 [.x5] s t ∧
      t.getReg .x5 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bP2 rfl (CodeAt.sub hc 10 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bP2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sR1 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 11) :
    ∃ t, Stp image b 2 (if (s.getReg .x5 + s.getReg .x14).toNat < (s.getReg .x12).toNat then 14 else 13) [.x15] s t ∧
      t.getReg .x15 = s.getReg .x5 + s.getReg .x14 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bR1 rfl (CodeAt.sub hc 11 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bR1.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem sR2 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 13) :
    ∃ t, Stp image b 1 14 [.x15] s t ∧
      t.getReg .x15 = s.getReg .x12 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bR2 rfl (CodeAt.sub hc 13 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bR2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sR3 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 14) :
    ∃ t, Stp image b 2 (if (s.getReg .x15 + s.getReg .x14).toNat < (s.getReg .x12).toNat then 17 else 16) [.x16] s t ∧
      t.getReg .x16 = s.getReg .x15 + s.getReg .x14 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bR3 rfl (CodeAt.sub hc 14 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bR3.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem sR4 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 16) :
    ∃ t, Stp image b 1 17 [.x16] s t ∧
      t.getReg .x16 = s.getReg .x12 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bR4 rfl (CodeAt.sub hc 16 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bR4.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sR5 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 17) :
    ∃ t, Stp image b 7 24 [.x5, .x6, .x7, .x13, .x15, .x16, .x28] s t ∧
      t.getReg .x5 = s.getReg .x16 ∧
      t.getReg .x6 = s.getReg .x10 + s.getReg .x5 ∧
      t.getReg .x7 = s.getReg .x10 + s.getReg .x15 ∧
      t.getReg .x13 = s.getReg .x11 + s.getReg .x16 ∧
      t.getReg .x15 = s.getReg .x10 + s.getReg .x15 ∧
      t.getReg .x16 = s.getReg .x10 + s.getReg .x16 ∧
      t.getReg .x28 = s.getReg .x11 + s.getReg .x5 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bR5 rfl (CodeAt.sub hc 17 7 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bR5.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sS1 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 24) (h1 : Ok (s.getReg .x6)) (h2 : Ok (s.getReg .x7)) :
    ∃ t, Stp image b 3 (if (s.getReg .x6).toNat < (s.getReg .x15).toNat then 27 else 38) [.x29, .x30] s t ∧
      t.getReg .x29 = s.getMem (s.getReg .x6) ∧
      t.getReg .x30 = s.getMem (s.getReg .x7) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bS1 rfl (CodeAt.sub hc 24 3 (by decide)) s hpc (by simp only [Result.obligs, bS1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bS1.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem sS2 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 27) :
    ∃ t, Stp image b 1 (if (s.getReg .x7).toNat < (s.getReg .x16).toNat then 28 else 35) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bS2 rfl (CodeAt.sub hc 27 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bS2.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem sS3 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 28) (h1 : Ok (s.getReg .x29)) (h2 : Ok (s.getReg .x30)) :
    ∃ t, Stp image b 3 (if (s.getMem (s.getReg .x29)).toNat < (s.getMem (s.getReg .x30)).toNat then 35 else 31) [.x17, .x31] s t ∧
      t.getReg .x17 = s.getMem (s.getReg .x29) ∧
      t.getReg .x31 = s.getMem (s.getReg .x30) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bS3 rfl (CodeAt.sub hc 28 3 (by decide)) s hpc (by simp only [Result.obligs, bS3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bS3.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem sS4 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 31) :
    ∃ t, Stp image b 1 (if s.getReg .x17 = s.getReg .x31 then 32 else 38) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bS4 rfl (CodeAt.sub hc 31 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bS4.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem sS5 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 32) (h1 : Ok (s.getReg .x29 + 8#64)) (h2 : Ok (s.getReg .x30 + 8#64)) :
    ∃ t, Stp image b 3 (if (s.getMem (s.getReg .x30 + 8#64)).toNat < (s.getMem (s.getReg .x29 + 8#64)).toNat then 38 else 35) [.x17, .x31] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bS5 rfl (CodeAt.sub hc 32 3 (by decide)) s hpc (by simp only [Result.obligs, bS5.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bS5.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem sL (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 35) (h : Ok (s.getReg .x28)) :
    ∃ t, Stp image b 3 40 [.x6] s t ∧
      t.getReg .x6 = s.getReg .x6 + 8#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x28 then s.getReg .x29 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bL rfl (CodeAt.sub hc 35 3 (by decide)) s hpc (by simp only [Result.obligs, bL.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact h), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), fun a => by simp only [SymState.toState_getMem, bL.res, memEval, Addr.eval, E.eval, BitVec.add_zero]⟩
  rw [SymState.toState_pc]; dsimp only [bL.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sRt (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 38) (h : Ok (s.getReg .x28)) :
    ∃ t, Stp image b 4 (if (s.getReg .x28 + 8#64).toNat < (s.getReg .x13).toNat then 24 else 42) [.x7, .x28] s t ∧
      t.getReg .x7 = s.getReg .x7 + 8#64 ∧
      t.getReg .x28 = s.getReg .x28 + 8#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x28 then s.getReg .x30 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bRt rfl (CodeAt.sub hc 38 4 (by decide)) s hpc (by simp only [Result.obligs, bRt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact h), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), fun a => by simp only [SymState.toState_getMem, bRt.res, memEval, Addr.eval, E.eval, BitVec.add_zero]⟩
  rw [SymState.toState_pc]; dsimp only [bRt.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem sQ (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 40) :
    ∃ t, Stp image b 2 (if (s.getReg .x28 + 8#64).toNat < (s.getReg .x13).toNat then 24 else 42) [.x28] s t ∧
      t.getReg .x28 = s.getReg .x28 + 8#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bQ rfl (CodeAt.sub hc 40 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bQ.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem sE (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 42) :
    ∃ t, Stp image b 1 (if (s.getReg .x5).toNat < (s.getReg .x12).toNat then 11 else 43) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bE rfl (CodeAt.sub hc 42 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bE.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem sW (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 43) :
    ∃ t, Stp image b 5 9 [.x5, .x10, .x11, .x14] s t ∧
      t.getReg .x10 = s.getReg .x11 ∧
      t.getReg .x11 = s.getReg .x10 ∧
      t.getReg .x14 = s.getReg .x14 <<< 1 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bW rfl (CodeAt.sub hc 43 5 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bW.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sT0 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 48) :
    ∃ t, Stp image b 5 53 [.x12, .x17, .x31] s t ∧
      t.getReg .x12 = s.getReg .x10 + s.getReg .x12 + 18446744073709551608#64 ∧
      t.getReg .x17 = 0#64 ∧
      t.getReg .x31 = 1#64 <<< 48 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bT0 rfl (CodeAt.sub hc 48 5 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bT0.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sT1 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 53) :
    ∃ t, Stp image b 1 (if (s.getReg .x10).toNat < (s.getReg .x12).toNat then 54 else 71) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bT1 rfl (CodeAt.sub hc 53 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bT1.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem sT2 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 54)
    (h1 : Ok (s.getReg .x10)) (h2 : Ok (s.getReg .x10 + 8#64)) (h3 : Ok (s.getMem (s.getReg .x10))) (h4 : Ok (s.getMem (s.getReg .x10 + 8#64))) :
    ∃ t, Stp image b 6 (if s.getMem (s.getMem (s.getReg .x10)) = s.getMem (s.getMem (s.getReg .x10 + 8#64)) then 60 else 53) [.x5, .x6, .x10, .x29, .x30] s t ∧
      t.getReg .x10 = s.getReg .x10 + 8#64 ∧
      t.getReg .x29 = s.getMem (s.getReg .x10) ∧
      t.getReg .x30 = s.getMem (s.getReg .x10 + 8#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bT2 rfl (CodeAt.sub hc 54 6 (by decide)) s hpc (by simp only [Result.obligs, bT2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h4, h3, h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bT2.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem sT3 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 60) (h1 : Ok (s.getReg .x29 + 8#64)) (h2 : Ok (s.getReg .x30 + 8#64)) :
    ∃ t, Stp image b 3 (if s.getMem (s.getReg .x29 + 8#64) = s.getMem (s.getReg .x30 + 8#64) then 63 else 53) [.x5, .x6] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bT3 rfl (CodeAt.sub hc 60 3 (by decide)) s hpc (by simp only [Result.obligs, bT3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bT3.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem sT4 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 63)
    (h1 : Ok (s.getReg .x29 + 16#64)) (h2 : Ok (s.getReg .x30 + 16#64)) (hn : s.getReg .x30 + 16#64 ≠ s.getReg .x29 + 16#64) :
    ∃ t, Stp image b 8 53 [.x5, .x17] s t ∧
      t.getReg .x17 = 1#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x30 + 16#64 then s.getMem (s.getReg .x30 + 16#64) ||| s.getReg .x31 else if a = s.getReg .x29 + 16#64 then s.getMem (s.getReg .x29 + 16#64) ||| s.getReg .x31 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bT4 rfl (CodeAt.sub hc 63 8 (by decide)) s hpc (by simp only [Result.obligs, bT4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]; exact ⟨hn, h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), fun a => by simp only [SymState.toState_getMem, bT4.res, memEval, Addr.eval, E.eval, BinOp.eval]; rfl⟩
  rw [SymState.toState_pc]; dsimp only [bT4.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

end ShrincsGolfCandidate.S2769.Machine.Sr
