import ShrincsGolfCandidate.Match.Machine.SrBatchNeed

/-! # Tree search, second phase: the straight-line blocks between the calls. `uN` starts at instruction `N` of `ms_search`. -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000

variable {image : Image} {b : Word}

theorem evO (x y : Word) : BinOp.or.eval x y = x ||| y := rfl
theorem evLr (x y : Word) : BinOp.sll.eval x y = x <<< (y.toNat % 64) := rfl
macro "sr_ev2" b:ident : tactic => `(tactic| (simp only [Result.obligs, SymState.toState_getMem, $b:ident, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN, evO,
  evL _ 16 (by decide), evL _ 32 (by decide), evL _ 6 (by decide), evL _ 5 (by decide), evL _ 3 (by decide), evL _ 1 (by decide), evR _ 32 (by decide), evR _ 48 (by decide),
  BitVec.add_zero] <;> try simp only [evLr]))

shrincs_block cu200 := symRun { noAlias := true } (bs 200 9) 0x1000#64 9
theorem u200 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 200) (h0 : Ok ((((s.getReg .x8) <<< 1) <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 120#64))) (h1 : Ok (s.getReg .x9 + 120#64)) (h2 : Ok (s.getReg .x9 + 104#64)) :
    ∃ t, Stp image b 9 209 [.x5, .x6, .x26, .x27] s t ∧
      t.getReg .x5 = (((s.getReg .x8) <<< 1) <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 120#64) ∧
      t.getReg .x6 = s.getMem (s.getReg .x9 + 120#64) ∧
      t.getReg .x26 = 0#64 ∧
      t.getReg .x27 = ((s.getMem ((((s.getReg .x8) <<< 1) <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 120#64))) <<< 32) >>> 32 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu200 rfl (CodeAt.sub hc 200 9 (by decide)) s hpc (by sr_ev2 cu200.res; exact ⟨h0, h1, h2⟩), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu200.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu209 := symRun { noAlias := true } (bs 209 1) 0x1000#64 9
theorem u209 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 209) :
    ∃ t, Stp image b 1 (if s.getReg .x27 = 0#64 then 271 else 210) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu209 rfl (CodeAt.sub hc 209 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu209.res, E.eval]; exact pcT (by sr_c) rfl rfl

shrincs_block cu210 := symRun { noAlias := true } (bs 210 1) 0x1000#64 9
theorem u210 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 210) :
    ∃ t, Stp image b 1 211 [.x14] s t ∧
      t.getReg .x14 = 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu210 rfl (CodeAt.sub hc 210 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu210.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu212 := symRun { noAlias := true } (bs 212 2) 0x1000#64 2
theorem u212 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 212) :
    ∃ t, Stp image b 2 214 [.x10, .x11] s t ∧
      t.getReg .x10 = s.getReg .x27 + 18446744073709551615#64 ∧
      t.getReg .x11 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu212 rfl (CodeAt.sub hc 212 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu212.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu215 := symRun { noAlias := true } (bs 215 3) 0x1000#64 3
theorem u215 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 215) :
    ∃ t, Stp image b 3 (if ((s.getReg .x8) <<< 1).toNat < (s.getReg .x20).toNat then 218 else 219) [.x5, .x31] s t ∧
      t.getReg .x5 = (s.getReg .x8) <<< 1 ∧
      t.getReg .x31 = s.getReg .x23 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu215 rfl (CodeAt.sub hc 215 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu215.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu218 := symRun { noAlias := true } (bs 218 1) 0x1000#64 9
theorem u218 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 218) (h0 : Ok (s.getReg .x9 + 88#64)) :
    ∃ t, Stp image b 1 219 [.x31] s t ∧
      t.getReg .x31 = s.getMem (s.getReg .x9 + 88#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu218 rfl (CodeAt.sub hc 218 1 (by decide)) s hpc (by sr_ev2 cu218.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu218.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu219 := symRun { noAlias := true } (bs 219 10) 0x1000#64 10
theorem u219 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 219) (h0 : Ok (((s.getReg .x5 ||| 1#64) <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 120#64) + ((s.getMem (s.getReg .x10) &&& s.getReg .x31) <<< 3))) (h1 : Ok (s.getReg .x9 + 120#64)) (h2 : Ok (s.getReg .x9 + 104#64)) (h3 : Ok (s.getReg .x10)) :
    ∃ t, Stp image b 10 229 [.x5, .x6, .x30] s t ∧
      t.getReg .x5 = s.getMem (((s.getReg .x5 ||| 1#64) <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 120#64) + ((s.getMem (s.getReg .x10) &&& s.getReg .x31) <<< 3)) ∧
      t.getReg .x6 = s.getMem (s.getReg .x9 + 120#64) ∧
      t.getReg .x30 = (s.getMem (s.getReg .x10) &&& s.getReg .x31) <<< 3 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu219 rfl (CodeAt.sub hc 219 10 (by decide)) s hpc (by sr_ev2 cu219.res; exact ⟨h0, h1, h2, h3⟩), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu219.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu229 := symRun { noAlias := true } (bs 229 3) 0x1000#64 3
theorem u229 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 229) (h0 : Ok (s.getReg .x2 + 112#64)) :
    ∃ t, Stp image b 3 232 [.x5] s t ∧
      t.getReg .x5 = ((s.getReg .x5) <<< 32) >>> 32 ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 112#64 then ((s.getReg .x5) <<< 32) >>> 32 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu229 rfl (CodeAt.sub hc 229 3 (by decide)) s hpc (by sr_ev2 cu229.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), fun a => by sr_ev2 cu229.res <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [cu229.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu232 := symRun { noAlias := true } (bs 232 2) 0x1000#64 2
theorem u232 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 232) (h0 : Ok (s.getReg .x2 + 112#64)) :
    ∃ t, Stp image b 2 (if s.getMem (s.getReg .x2 + 112#64) = 0#64 then 261 else 234) [.x7] s t ∧
      t.getReg .x7 = s.getMem (s.getReg .x2 + 112#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu232 rfl (CodeAt.sub hc 232 2 (by decide)) s hpc (by sr_ev2 cu232.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu232.res, E.eval]; exact pcT (by sr_c) rfl rfl

shrincs_block cu234 := symRun { noAlias := true } (bs 234 2) 0x1000#64 2
theorem u234 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 234) (h0 : Ok (s.getReg .x9 + 16#64)) :
    ∃ t, Stp image b 2 (if s.getReg .x26 = s.getMem (s.getReg .x9 + 16#64) then 261 else 236) [.x5] s t ∧
      t.getReg .x5 = s.getMem (s.getReg .x9 + 16#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu234 rfl (CodeAt.sub hc 234 2 (by decide)) s hpc (by sr_ev2 cu234.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu234.res, E.eval]; exact pcT (by sr_c) rfl rfl

shrincs_block cu236 := symRun { noAlias := true } (bs 236 9) 0x1000#64 9
theorem u236 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 236) (h0 : ((s.getReg .x7 + 18446744073709551615#64) <<< 3) + 1179648#64 ≠ s.getReg .x2 + 128#64) (h1 : Ok (((s.getReg .x7 + 18446744073709551615#64) <<< 3) + 1179648#64)) (h2 : Ok (s.getReg .x2 + 128#64)) :
    ∃ t, Stp image b 9 245 [.x5, .x6, .x10, .x11] s t ∧
      t.getReg .x5 = s.getMem (((s.getReg .x7 + 18446744073709551615#64) <<< 3) + 1179648#64) ∧
      t.getReg .x6 = 1179648#64 ∧
      t.getReg .x10 = s.getReg .x27 + 18446744073709551615#64 ∧
      t.getReg .x11 = s.getReg .x7 + 18446744073709551615#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 128#64 then (s.getReg .x27 + 18446744073709551615#64) ||| ((s.getReg .x7 + 18446744073709551615#64) <<< 16) else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu236 rfl (CodeAt.sub hc 236 9 (by decide)) s hpc (by sr_ev2 cu236.res; exact ⟨h0, h1, h2⟩), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), (rfl), (rfl), fun a => by sr_ev2 cu236.res <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [cu236.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu246 := symRun { noAlias := true } (bs 246 5) 0x1000#64 5
theorem u246 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 246) (h0 : Ok (s.getReg .x2 + 112#64)) (h1 : Ok (s.getReg .x11 + 16#64)) :
    ∃ t, Stp image b 5 (if s.getReg .x5 = 0#64 then 251 else 255) [.x6] s t ∧
      t.getReg .x6 = s.getReg .x5 + 18446744073709551615#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 112#64 then (s.getMem (s.getReg .x11 + 16#64)) >>> 48 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu246 rfl (CodeAt.sub hc 246 5 (by decide)) s hpc (by sr_ev2 cu246.res; exact ⟨h0, h1⟩), ?_, SymState.regsPreserved rfl s _⟩, (rfl), fun a => by sr_ev2 cu246.res <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [cu246.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu252 := symRun { noAlias := true } (bs 252 1) 0x1000#64 9
theorem u252 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 252) (h0 : Ok (s.getReg .x2 + 128#64)) :
    ∃ t, Stp image b 1 253 [.x12] s t ∧
      t.getReg .x12 = s.getMem (s.getReg .x2 + 128#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu252 rfl (CodeAt.sub hc 252 1 (by decide)) s hpc (by sr_ev2 cu252.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu252.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu254 := symRun { noAlias := true } (bs 254 1) 0x1000#64 9
theorem u254 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 254) :
    ∃ t, Stp image b 1 255 [.x6] s t ∧
      t.getReg .x6 = s.getReg .x25 + 18446744073709551615#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu254 rfl (CodeAt.sub hc 254 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu254.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu255 := symRun { noAlias := true } (bs 255 6) 0x1000#64 6
theorem u255 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 255) (h0 : Ok (((s.getReg .x26) <<< 3) + 1212416#64)) :
    ∃ t, Stp image b 6 232 [.x5, .x7, .x26] s t ∧
      t.getReg .x5 = ((s.getReg .x26) <<< 3) + 1212416#64 ∧
      t.getReg .x7 = (s.getReg .x26) <<< 3 ∧
      t.getReg .x26 = s.getReg .x26 + 1#64 ∧
      ∀ a, t.getMem a = if a = ((s.getReg .x26) <<< 3) + 1212416#64 then s.getReg .x6 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu255 rfl (CodeAt.sub hc 255 6 (by decide)) s hpc (by sr_ev2 cu255.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), (rfl), fun a => by sr_ev2 cu255.res <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [cu255.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu261 := symRun { noAlias := true } (bs 261 1) 0x1000#64 9
theorem u261 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 261) :
    ∃ t, Stp image b 1 262 [.x14] s t ∧
      t.getReg .x14 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu261 rfl (CodeAt.sub hc 261 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu261.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu263 := symRun { noAlias := true } (bs 263 2) 0x1000#64 2
theorem u263 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 263) (h0 : Ok (s.getReg .x9 + 16#64)) :
    ∃ t, Stp image b 2 (if s.getReg .x26 = s.getMem (s.getReg .x9 + 16#64) then 271 else 265) [.x5] s t ∧
      t.getReg .x5 = s.getMem (s.getReg .x9 + 16#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu263 rfl (CodeAt.sub hc 263 2 (by decide)) s hpc (by sr_ev2 cu263.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu263.res, E.eval]; exact pcT (by sr_c) rfl rfl

shrincs_block cu265 := symRun { noAlias := true } (bs 265 2) 0x1000#64 2
theorem u265 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 265) :
    ∃ t, Stp image b 2 267 [.x10, .x11] s t ∧
      t.getReg .x10 = s.getReg .x27 + 18446744073709551615#64 ∧
      t.getReg .x11 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu265 rfl (CodeAt.sub hc 265 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu265.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu268 := symRun { noAlias := true } (bs 268 3) 0x1000#64 3
theorem u268 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 268) (h0 : Ok (s.getReg .x10 + 16#64)) :
    ∃ t, Stp image b 3 209 [.x27] s t ∧
      t.getReg .x27 = (s.getMem (s.getReg .x10 + 16#64)) >>> 48 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu268 rfl (CodeAt.sub hc 268 3 (by decide)) s hpc (by sr_ev2 cu268.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu268.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu273 := symRun { noAlias := true } (bs 273 2) 0x1000#64 2
theorem u273 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 273) :
    ∃ t, Stp image b 2 (if (s.getReg .x8).toNat < (s.getReg .x20).toNat then 275 else 276) [.x31] s t ∧
      t.getReg .x31 = s.getReg .x23 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu273 rfl (CodeAt.sub hc 273 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu273.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu275 := symRun { noAlias := true } (bs 275 1) 0x1000#64 9
theorem u275 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 275) (h0 : Ok (s.getReg .x9 + 24#64)) :
    ∃ t, Stp image b 1 276 [.x31] s t ∧
      t.getReg .x31 = s.getMem (s.getReg .x9 + 24#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu275 rfl (CodeAt.sub hc 275 1 (by decide)) s hpc (by sr_ev2 cu275.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu275.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu276 := symRun { noAlias := true } (bs 276 2) 0x1000#64 9
theorem u276 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 276) :
    ∃ t, Run image s t 5 ∧ t.pc = ad b 278 ∧ RegsPreserved [.x5, .x31] s t ∧
      t.getReg .x5 = s.getReg .x8 &&& 1#64 ∧
      t.getReg .x31 = s.getReg .x31 * (s.getReg .x8 &&& 1#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨cu276.res.steps, cu276.res.cycles, by decide, by decide, symRun_reloc cu276 rfl (CodeAt.sub hc 276 2 (by decide)) s hpc (by trivial)⟩, ?_, SymState.regsPreserved rfl s _, (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu276.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu278 := symRun { noAlias := true } (bs 278 6) 0x1000#64 6
theorem u278 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 278) (h0 : Ok (s.getReg .x9 + 56#64)) (h1 : Ok (s.getReg .x9 + 40#64)) :
    ∃ t, Stp image b 6 284 [.x5, .x6] s t ∧
      t.getReg .x5 = ((s.getReg .x8) <<< ((s.getMem (s.getReg .x9 + 40#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 56#64) ∧
      t.getReg .x6 = ((s.getReg .x8) <<< ((s.getMem (s.getReg .x9 + 40#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 56#64) + ((s.getReg .x31) <<< 3) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu278 rfl (CodeAt.sub hc 278 6 (by decide)) s hpc (by sr_ev2 cu278.res; exact ⟨h0, h1⟩), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu278.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu287 := symRun { noAlias := true } (bs 287 5) 0x1000#64 5
theorem u287 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 287) (h0 : Ok (s.getReg .x9 + 56#64)) :
    ∃ t, Stp image b 5 292 [.x11, .x12, .x14, .x15] s t ∧
      t.getReg .x11 = 1212416#64 ∧
      t.getReg .x12 = ((s.getReg .x26) <<< 3) + 1212416#64 ∧
      t.getReg .x14 = 48#64 ∧
      t.getReg .x15 = s.getMem (s.getReg .x9 + 56#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu287 rfl (CodeAt.sub hc 287 5 (by decide)) s hpc (by sr_ev2 cu287.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu287.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu292 := symRun { noAlias := true } (bs 292 1) 0x1000#64 9
theorem u292 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 292) :
    ∃ t, Stp image b 1 (if (s.getReg .x11).toNat < (s.getReg .x12).toNat then 293 else 304) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu292 rfl (CodeAt.sub hc 292 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu292.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu293 := symRun { noAlias := true } (bs 293 9) 0x1000#64 9
theorem u293 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 293) (h0 : Ok (s.getReg .x13 + ((((s.getMem (s.getReg .x11)) <<< 1) + s.getMem (s.getReg .x11)) <<< 3) + 16#64)) (h1 : Ok (s.getReg .x11)) :
    ∃ t, Stp image b 9 (if (s.getMem (s.getReg .x13 + ((((s.getMem (s.getReg .x11)) <<< 1) + s.getMem (s.getReg .x11)) <<< 3) + 16#64)) >>> 48 = 0#64 then 302 else 292) [.x5, .x10, .x11] s t ∧
      t.getReg .x5 = (s.getMem (s.getReg .x13 + ((((s.getMem (s.getReg .x11)) <<< 1) + s.getMem (s.getReg .x11)) <<< 3) + 16#64)) >>> 48 ∧
      t.getReg .x10 = s.getMem (s.getReg .x11) ∧
      t.getReg .x11 = s.getReg .x11 + 8#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu293 rfl (CodeAt.sub hc 293 9 (by decide)) s hpc (by sr_ev2 cu293.res; exact ⟨h0, h1⟩), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu293.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu303 := symRun { noAlias := true } (bs 303 1) 0x1000#64 9
theorem u303 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 303) :
    ∃ t, Stp image b 1 292 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu303 rfl (CodeAt.sub hc 303 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu303.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu122 := symRun { noAlias := true } (bs 122 3) 0x1000#64 3
theorem u122 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 122) (h0 : Ok (s.getReg .x22 + ((s.getReg .x8) <<< 5))) :
    ∃ t, Stp image b 3 125 [.x5, .x24, .x25] s t ∧
      t.getReg .x5 = (s.getReg .x8) <<< 5 ∧
      t.getReg .x24 = s.getReg .x22 + ((s.getReg .x8) <<< 5) ∧
      t.getReg .x25 = s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 5)) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu122 rfl (CodeAt.sub hc 122 3 (by decide)) s hpc (by sr_ev2 cu122.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu122.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu125 := symRun { noAlias := true } (bs 125 1) 0x1000#64 9
theorem u125 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 125) :
    ∃ t, Stp image b 1 (if (s.getReg .x25).toNat < (s.getReg .x21).toNat then 126 else 129) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu125 rfl (CodeAt.sub hc 125 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu125.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu128 := symRun { noAlias := true } (bs 128 1) 0x1000#64 9
theorem u128 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 128) :
    ∃ t, Stp image b 1 125 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu128 rfl (CodeAt.sub hc 128 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu128.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu129 := symRun { noAlias := true } (bs 129 3) 0x1000#64 3
theorem u129 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 129) (h0 : Ok (s.getReg .x24 + 8#64)) :
    ∃ t, Stp image b 3 132 [.x5, .x26] s t ∧
      t.getReg .x5 = 1212416#64 ∧
      t.getReg .x26 = 0#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x24 + 8#64 then s.getReg .x25 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu129 rfl (CodeAt.sub hc 129 3 (by decide)) s hpc (by sr_ev2 cu129.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), fun a => by sr_ev2 cu129.res <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [cu129.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu136 := symRun { noAlias := true } (bs 136 1) 0x1000#64 9
theorem u136 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 136) :
    ∃ t, Stp image b 1 271 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu136 rfl (CodeAt.sub hc 136 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu136.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu137 := symRun { noAlias := true } (bs 137 3) 0x1000#64 3
theorem u137 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 137) (h0 : Ok (s.getReg .x22 + ((s.getReg .x8) <<< 5))) :
    ∃ t, Stp image b 3 140 [.x5, .x24, .x25] s t ∧
      t.getReg .x5 = (s.getReg .x8) <<< 5 ∧
      t.getReg .x24 = s.getReg .x22 + ((s.getReg .x8) <<< 5) ∧
      t.getReg .x25 = s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 5)) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu137 rfl (CodeAt.sub hc 137 3 (by decide)) s hpc (by sr_ev2 cu137.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu137.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu140 := symRun { noAlias := true } (bs 140 2) 0x1000#64 2
theorem u140 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 140) (h0 : Ok (s.getReg .x9 + 16#64)) :
    ∃ t, Stp image b 2 (if (s.getReg .x25).toNat < (s.getMem (s.getReg .x9 + 16#64)).toNat then 142 else 168) [.x5] s t ∧
      t.getReg .x5 = s.getMem (s.getReg .x9 + 16#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu140 rfl (CodeAt.sub hc 140 2 (by decide)) s hpc (by sr_ev2 cu140.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu140.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu142 := symRun { noAlias := true } (bs 142 2) 0x1000#64 2
theorem u142 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 142) (h0 : Ok (s.getReg .x24 + 24#64)) :
    ∃ t, Stp image b 2 (if s.getMem (s.getReg .x24 + 24#64) = 0#64 then 144 else 164) [.x7] s t ∧
      t.getReg .x7 = s.getMem (s.getReg .x24 + 24#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu142 rfl (CodeAt.sub hc 142 2 (by decide)) s hpc (by sr_ev2 cu142.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu142.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu144 := symRun { noAlias := true } (bs 144 7) 0x1000#64 7
theorem u144 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 144) (h0 : Ok (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 40#64)) (h1 : Ok (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 8#64)) (h2 : Ok (s.getReg .x24 + 8#64)) :
    ∃ t, Stp image b 7 (if (s.getMem (s.getReg .x24 + 8#64)).toNat < (s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 8#64) + s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 40#64)).toNat then 151 else 168) [.x5, .x6, .x7, .x28, .x29] s t ∧
      t.getReg .x5 = s.getMem (s.getReg .x24 + 8#64) ∧
      t.getReg .x6 = s.getReg .x22 + ((s.getReg .x8) <<< 6) ∧
      t.getReg .x7 = s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 8#64) ∧
      t.getReg .x28 = s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 40#64) ∧
      t.getReg .x29 = s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 8#64) + s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 40#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu144 rfl (CodeAt.sub hc 144 7 (by decide)) s hpc (by sr_ev2 cu144.res; exact ⟨h0, h1, h2⟩), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu144.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu151 := symRun { noAlias := true } (bs 151 3) 0x1000#64 3
theorem u151 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 151) :
    ∃ t, Stp image b 3 (if s.getReg .x5 &&& 1#64 = 0#64 then 155 else 154) [.x6, .x10] s t ∧
      t.getReg .x6 = s.getReg .x5 &&& 1#64 ∧
      t.getReg .x10 = (s.getReg .x5) >>> 1 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu151 rfl (CodeAt.sub hc 151 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu151.res, E.eval]; exact pcT (by sr_c) rfl rfl

shrincs_block cu154 := symRun { noAlias := true } (bs 154 1) 0x1000#64 9
theorem u154 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 154) :
    ∃ t, Stp image b 1 155 [.x7] s t ∧
      t.getReg .x7 = s.getReg .x28 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu154 rfl (CodeAt.sub hc 154 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu154.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu155 := symRun { noAlias := true } (bs 155 1) 0x1000#64 9
theorem u155 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 155) :
    ∃ t, Stp image b 1 (if (s.getReg .x10).toNat < (s.getReg .x7).toNat then 159 else 156) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu155 rfl (CodeAt.sub hc 155 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu155.res, E.eval]; exact pcT (by sr_c) rfl rfl

shrincs_block cu156 := symRun { noAlias := true } (bs 156 3) 0x1000#64 3
theorem u156 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 156) (h0 : Ok (s.getReg .x24 + 8#64)) :
    ∃ t, Stp image b 3 140 [.x5] s t ∧
      t.getReg .x5 = s.getReg .x5 + 1#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x24 + 8#64 then s.getReg .x5 + 1#64 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu156 rfl (CodeAt.sub hc 156 3 (by decide)) s hpc (by sr_ev2 cu156.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), fun a => by sr_ev2 cu156.res <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [cu156.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu159 := symRun { noAlias := true } (bs 159 3) 0x1000#64 3
theorem u159 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 159) :
    ∃ t, Stp image b 3 162 [.x8, .x9] s t ∧
      t.getReg .x8 = ((s.getReg .x8) <<< 1) + s.getReg .x6 ∧
      t.getReg .x9 = s.getReg .x9 + 64#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu159 rfl (CodeAt.sub hc 159 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu159.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu163 := symRun { noAlias := true } (bs 163 1) 0x1000#64 9
theorem u163 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 163) :
    ∃ t, Stp image b 1 140 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu163 rfl (CodeAt.sub hc 163 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu163.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu167 := symRun { noAlias := true } (bs 167 1) 0x1000#64 9
theorem u167 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 167) :
    ∃ t, Stp image b 1 140 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu167 rfl (CodeAt.sub hc 167 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu167.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

end ShrincsGolfCandidate.S2769.Machine.Sr
