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

shrincs_block cu200 := symRun { noAlias := true } (bs 200 7) 0x1000#64 7
theorem u200 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 200) (h0 : Ok ((((s.getReg .x8) <<< 1) <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 120#64))) (h1 : Ok (s.getReg .x9 + 120#64)) (h2 : Ok (s.getReg .x9 + 104#64)) :
    ∃ t, Stp image b 7 207 [.x5, .x6, .x26, .x27] s t ∧
      t.getReg .x5 = (((s.getReg .x8) <<< 1) <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 120#64) ∧
      t.getReg .x6 = s.getMem (s.getReg .x9 + 120#64) ∧
      t.getReg .x26 = 0#64 ∧
      t.getReg .x27 = ((s.getMem ((((s.getReg .x8) <<< 1) <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 120#64))) <<< 32) >>> 32 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu200 rfl (hc.sub 200 7 (by decide)) s hpc (by sr_ev2 cu200.res; exact ⟨ok_al8 h0, ok_av4 h0, h1, h2⟩), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), (rfl), by simp only [SymState.toState_getReg, cu200.res, RegFile.get, E.eval, UnOp.eval, BinOp.eval, evA, evLr, evL _ 1 (by decide), BitVec.add_zero, sr_lwu0]; rfl, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu200.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu209 := symRun { noAlias := true } (bs 207 1) 0x1000#64 9
theorem u209 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 207) :
    ∃ t, Stp image b 1 (if s.getReg .x27 = 0#64 then 265 else 208) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu209 rfl (hc.sub 207 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu209.res, E.eval]; exact pcT (by sr_c) rfl rfl

shrincs_block cu210 := symRun { noAlias := true } (bs 208 1) 0x1000#64 9
theorem u210 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 208) :
    ∃ t, Stp image b 1 209 [.x14] s t ∧
      t.getReg .x14 = 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu210 rfl (hc.sub 208 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu210.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu212 := symRun { noAlias := true } (bs 210 2) 0x1000#64 2
theorem u212 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 210) :
    ∃ t, Stp image b 2 212 [.x10, .x11] s t ∧
      t.getReg .x10 = s.getReg .x27 + 18446744073709551615#64 ∧
      t.getReg .x11 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu212 rfl (hc.sub 210 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu212.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu215 := symRun { noAlias := true } (bs 213 3) 0x1000#64 3
theorem u215 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 213) :
    ∃ t, Stp image b 3 (if ((s.getReg .x8) <<< 1).toNat < (s.getReg .x20).toNat then 216 else 217) [.x5, .x31] s t ∧
      t.getReg .x5 = (s.getReg .x8) <<< 1 ∧
      t.getReg .x31 = s.getReg .x23 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu215 rfl (hc.sub 213 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu215.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu218 := symRun { noAlias := true } (bs 216 1) 0x1000#64 9
theorem u218 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 216) (h0 : Ok (s.getReg .x9 + 88#64)) :
    ∃ t, Stp image b 1 217 [.x31] s t ∧
      t.getReg .x31 = s.getMem (s.getReg .x9 + 88#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu218 rfl (hc.sub 216 1 (by decide)) s hpc (by sr_ev2 cu218.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu218.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu219 := symRun { noAlias := true } (bs 217 10) 0x1000#64 10
theorem u219 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 217) (h0 : Ok (((s.getReg .x5 ||| 1#64) <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 120#64) + ((s.getMem (s.getReg .x10) &&& s.getReg .x31) <<< 3))) (h1 : Ok (s.getReg .x9 + 120#64)) (h2 : Ok (s.getReg .x9 + 104#64)) (h3 : Ok (s.getReg .x10)) :
    ∃ t, Stp image b 10 227 [.x5, .x6, .x30] s t ∧
      t.getReg .x5 = ((s.getMem (((s.getReg .x5 ||| 1#64) <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 120#64) + ((s.getMem (s.getReg .x10) &&& s.getReg .x31) <<< 3))) <<< 32) >>> 32 ∧
      t.getReg .x6 = s.getMem (s.getReg .x9 + 120#64) ∧
      t.getReg .x30 = (s.getMem (s.getReg .x10) &&& s.getReg .x31) <<< 3 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu219 rfl (hc.sub 217 10 (by decide)) s hpc (by sr_ev2 cu219.res; exact ⟨ok_al8 h0, ok_av4 h0, h1, h2, h3⟩), ?_, SymState.regsPreserved rfl s _⟩, by simp only [SymState.toState_getReg, cu219.res, RegFile.get, E.eval, UnOp.eval, BinOp.eval, evA, evN, evO, evLr, evL _ 3 (by decide), BitVec.add_zero, sr_lwu0]; rfl, (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu219.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu229 := symRun { noAlias := true } (bs 227 1) 0x1000#64 1
theorem u229 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 227) (h0 : Ok (s.getReg .x2 + 112#64)) :
    ∃ t, Stp image b 1 228 [.x5] s t ∧
      t.getReg .x5 = s.getReg .x5 ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 112#64 then s.getReg .x5 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu229 rfl (hc.sub 227 1 (by decide)) s hpc (by sr_ev2 cu229.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), fun a => by sr_ev2 cu229.res <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [cu229.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu232 := symRun { noAlias := true } (bs 228 2) 0x1000#64 2
theorem u232 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 228) (h0 : Ok (s.getReg .x2 + 112#64)) :
    ∃ t, Stp image b 2 (if s.getMem (s.getReg .x2 + 112#64) = 0#64 then 256 else 230) [.x7] s t ∧
      t.getReg .x7 = s.getMem (s.getReg .x2 + 112#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu232 rfl (hc.sub 228 2 (by decide)) s hpc (by sr_ev2 cu232.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu232.res, E.eval]; exact pcT (by sr_c) rfl rfl

shrincs_block cu234 := symRun { noAlias := true } (bs 230 2) 0x1000#64 2
theorem u234 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 230) (h0 : Ok (s.getReg .x9 + 16#64)) :
    ∃ t, Stp image b 2 (if s.getReg .x26 = s.getMem (s.getReg .x9 + 16#64) then 256 else 232) [.x5] s t ∧
      t.getReg .x5 = s.getMem (s.getReg .x9 + 16#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu234 rfl (hc.sub 230 2 (by decide)) s hpc (by sr_ev2 cu234.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu234.res, E.eval]; exact pcT (by sr_c) rfl rfl

shrincs_block cu236 := symRun { noAlias := true } (bs 232 9) 0x1000#64 9
theorem u236 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 232) (h0 : ((s.getReg .x7 + 18446744073709551615#64) <<< 3) + 1179648#64 ≠ s.getReg .x2 + 128#64) (h1 : Ok (((s.getReg .x7 + 18446744073709551615#64) <<< 3) + 1179648#64)) (h2 : Ok (s.getReg .x2 + 128#64)) :
    ∃ t, Stp image b 9 241 [.x5, .x6, .x10, .x11] s t ∧
      t.getReg .x5 = s.getMem (((s.getReg .x7 + 18446744073709551615#64) <<< 3) + 1179648#64) ∧
      t.getReg .x6 = 1179648#64 ∧
      t.getReg .x10 = s.getReg .x27 + 18446744073709551615#64 ∧
      t.getReg .x11 = s.getReg .x7 + 18446744073709551615#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 128#64 then (s.getReg .x27 + 18446744073709551615#64) ||| ((s.getReg .x7 + 18446744073709551615#64) <<< 16) else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu236 rfl (hc.sub 232 9 (by decide)) s hpc (by sr_ev2 cu236.res; exact ⟨h0, h1, h2⟩), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), (rfl), (rfl), fun a => by sr_ev2 cu236.res <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [cu236.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu246 := symRun { noAlias := true } (bs 242 4) 0x1000#64 4
theorem u246 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 242) (h0 : Ok (s.getReg .x2 + 112#64)) (h1 : Ok (s.getReg .x11 + 16#64)) :
    ∃ t, Stp image b 4 (if s.getReg .x5 = 0#64 then 246 else 250) [.x6] s t ∧
      t.getReg .x6 = s.getReg .x5 + 18446744073709551615#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 112#64 then (s.getMem (s.getReg .x11 + 16#64)) >>> 48 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu246 rfl (hc.sub 242 4 (by decide)) s hpc (by sr_ev2 cu246.res; exact ⟨h0, ok_al8_16 h1, ok_av2_22 h1⟩), ?_, SymState.regsPreserved rfl s _⟩, (rfl), fun a => by sr_ev2 cu246.res; simp only [UnOp.eval, sr_lhu6]⟩
  rw [SymState.toState_pc]; dsimp only [cu246.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu252 := symRun { noAlias := true } (bs 247 1) 0x1000#64 9
theorem u252 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 247) (h0 : Ok (s.getReg .x2 + 128#64)) :
    ∃ t, Stp image b 1 248 [.x12] s t ∧
      t.getReg .x12 = s.getMem (s.getReg .x2 + 128#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu252 rfl (hc.sub 247 1 (by decide)) s hpc (by sr_ev2 cu252.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu252.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu254 := symRun { noAlias := true } (bs 249 1) 0x1000#64 9
theorem u254 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 249) :
    ∃ t, Stp image b 1 250 [.x6] s t ∧
      t.getReg .x6 = s.getReg .x25 + 18446744073709551615#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu254 rfl (hc.sub 249 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu254.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu255 := symRun { noAlias := true } (bs 250 6) 0x1000#64 6
theorem u255 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 250) (h0 : Ok (((s.getReg .x26) <<< 3) + 1212416#64)) :
    ∃ t, Stp image b 6 228 [.x5, .x7, .x26] s t ∧
      t.getReg .x5 = ((s.getReg .x26) <<< 3) + 1212416#64 ∧
      t.getReg .x7 = (s.getReg .x26) <<< 3 ∧
      t.getReg .x26 = s.getReg .x26 + 1#64 ∧
      ∀ a, t.getMem a = if a = ((s.getReg .x26) <<< 3) + 1212416#64 then s.getReg .x6 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu255 rfl (hc.sub 250 6 (by decide)) s hpc (by sr_ev2 cu255.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), (rfl), fun a => by sr_ev2 cu255.res <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [cu255.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu261 := symRun { noAlias := true } (bs 256 1) 0x1000#64 9
theorem u261 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 256) :
    ∃ t, Stp image b 1 257 [.x14] s t ∧
      t.getReg .x14 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu261 rfl (hc.sub 256 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu261.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu263 := symRun { noAlias := true } (bs 258 2) 0x1000#64 2
theorem u263 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 258) (h0 : Ok (s.getReg .x9 + 16#64)) :
    ∃ t, Stp image b 2 (if s.getReg .x26 = s.getMem (s.getReg .x9 + 16#64) then 265 else 260) [.x5] s t ∧
      t.getReg .x5 = s.getMem (s.getReg .x9 + 16#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu263 rfl (hc.sub 258 2 (by decide)) s hpc (by sr_ev2 cu263.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu263.res, E.eval]; exact pcT (by sr_c) rfl rfl

shrincs_block cu265 := symRun { noAlias := true } (bs 260 2) 0x1000#64 2
theorem u265 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 260) :
    ∃ t, Stp image b 2 262 [.x10, .x11] s t ∧
      t.getReg .x10 = s.getReg .x27 + 18446744073709551615#64 ∧
      t.getReg .x11 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu265 rfl (hc.sub 260 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu265.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu268 := symRun { noAlias := true } (bs 263 2) 0x1000#64 2
theorem u268 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 263) (h0 : Ok (s.getReg .x10 + 16#64)) :
    ∃ t, Stp image b 2 207 [.x27] s t ∧
      t.getReg .x27 = (s.getMem (s.getReg .x10 + 16#64)) >>> 48 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu268 rfl (hc.sub 263 2 (by decide)) s hpc (by sr_ev2 cu268.res; exact ⟨ok_al8_16 h0, ok_av2_22 h0⟩), ?_, SymState.regsPreserved rfl s _⟩, by simp only [SymState.toState_getReg, cu268.res, RegFile.get, E.eval, UnOp.eval, sr_lhu6]; rfl, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu268.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu273 := symRun { noAlias := true } (bs 267 2) 0x1000#64 2
theorem u273 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 267) :
    ∃ t, Stp image b 2 (if (s.getReg .x8).toNat < (s.getReg .x20).toNat then 269 else 270) [.x31] s t ∧
      t.getReg .x31 = s.getReg .x23 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu273 rfl (hc.sub 267 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu273.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu275 := symRun { noAlias := true } (bs 269 1) 0x1000#64 9
theorem u275 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 269) (h0 : Ok (s.getReg .x9 + 24#64)) :
    ∃ t, Stp image b 1 270 [.x31] s t ∧
      t.getReg .x31 = s.getMem (s.getReg .x9 + 24#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu275 rfl (hc.sub 269 1 (by decide)) s hpc (by sr_ev2 cu275.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu275.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu276 := symRun { noAlias := true } (bs 270 2) 0x1000#64 9
theorem u276 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 270) :
    ∃ t, Run image s t 5 ∧ t.pc = ad b 272 ∧ RegsPreserved [.x5, .x31] s t ∧
      t.getReg .x5 = s.getReg .x8 &&& 1#64 ∧
      t.getReg .x31 = s.getReg .x31 * (s.getReg .x8 &&& 1#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨cu276.res.steps, cu276.res.cycles, by decide, by decide, symRun_reloc cu276 rfl (hc.sub 270 2 (by decide)) s hpc (by trivial)⟩, ?_, SymState.regsPreserved rfl s _, (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu276.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu278 := symRun { noAlias := true } (bs 272 6) 0x1000#64 6
theorem u278 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 272) (h0 : Ok (s.getReg .x9 + 56#64)) (h1 : Ok (s.getReg .x9 + 40#64)) :
    ∃ t, Stp image b 6 278 [.x5, .x6] s t ∧
      t.getReg .x5 = ((s.getReg .x8) <<< ((s.getMem (s.getReg .x9 + 40#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 56#64) ∧
      t.getReg .x6 = ((s.getReg .x8) <<< ((s.getMem (s.getReg .x9 + 40#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 56#64) + ((s.getReg .x31) <<< 3) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu278 rfl (hc.sub 272 6 (by decide)) s hpc (by sr_ev2 cu278.res; exact ⟨h0, h1⟩), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu278.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu287 := symRun { noAlias := true } (bs 281 5) 0x1000#64 5
theorem u287 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 281) (h0 : Ok (s.getReg .x9 + 56#64)) :
    ∃ t, Stp image b 5 286 [.x11, .x12, .x14, .x15] s t ∧
      t.getReg .x11 = 1212416#64 ∧
      t.getReg .x12 = ((s.getReg .x26) <<< 3) + 1212416#64 ∧
      t.getReg .x14 = 48#64 ∧
      t.getReg .x15 = s.getMem (s.getReg .x9 + 56#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu287 rfl (hc.sub 281 5 (by decide)) s hpc (by sr_ev2 cu287.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu287.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu292 := symRun { noAlias := true } (bs 286 1) 0x1000#64 9
theorem u292 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 286) :
    ∃ t, Stp image b 1 (if (s.getReg .x11).toNat < (s.getReg .x12).toNat then 287 else 297) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu292 rfl (hc.sub 286 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu292.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu293 := symRun { noAlias := true } (bs 287 8) 0x1000#64 8
theorem u293 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 287) (h0 : Ok (s.getReg .x13 + ((((s.getMem (s.getReg .x11)) <<< 1) + s.getMem (s.getReg .x11)) <<< 3) + 16#64)) (h1 : Ok (s.getReg .x11)) :
    ∃ t, Stp image b 8 (if (s.getMem (s.getReg .x13 + ((((s.getMem (s.getReg .x11)) <<< 1) + s.getMem (s.getReg .x11)) <<< 3) + 16#64)) >>> 48 = 0#64 then 295 else 286) [.x5, .x10, .x11] s t ∧
      t.getReg .x5 = (s.getMem (s.getReg .x13 + ((((s.getMem (s.getReg .x11)) <<< 1) + s.getMem (s.getReg .x11)) <<< 3) + 16#64)) >>> 48 ∧
      t.getReg .x10 = s.getMem (s.getReg .x11) ∧
      t.getReg .x11 = s.getReg .x11 + 8#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu293 rfl (hc.sub 287 8 (by decide)) s hpc (by sr_ev2 cu293.res; exact ⟨ok_al8_16 h0, ok_av2_22 h0, h1⟩), ?_, SymState.regsPreserved rfl s _⟩, by simp only [SymState.toState_getReg, cu293.res, RegFile.get, E.eval, UnOp.eval, BinOp.eval, sr_lhu6]; rfl, (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; simp only [cu293.res, E.eval, UnOp.eval, BinOp.eval, CmpOp.eval, sr_lhu6]; exact pcF (by sr_c) rfl rfl

shrincs_block cu303 := symRun { noAlias := true } (bs 296 1) 0x1000#64 9
theorem u303 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 296) :
    ∃ t, Stp image b 1 286 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu303 rfl (hc.sub 296 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu303.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu122 := symRun { noAlias := true } (bs 122 3) 0x1000#64 3
theorem u122 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 122) (h0 : Ok (s.getReg .x22 + ((s.getReg .x8) <<< 5))) :
    ∃ t, Stp image b 3 125 [.x5, .x24, .x25] s t ∧
      t.getReg .x5 = (s.getReg .x8) <<< 5 ∧
      t.getReg .x24 = s.getReg .x22 + ((s.getReg .x8) <<< 5) ∧
      t.getReg .x25 = s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 5)) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu122 rfl (hc.sub 122 3 (by decide)) s hpc (by sr_ev2 cu122.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu122.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu125 := symRun { noAlias := true } (bs 125 1) 0x1000#64 9
theorem u125 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 125) :
    ∃ t, Stp image b 1 (if (s.getReg .x25).toNat < (s.getReg .x21).toNat then 126 else 129) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu125 rfl (hc.sub 125 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu125.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu128 := symRun { noAlias := true } (bs 128 1) 0x1000#64 9
theorem u128 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 128) :
    ∃ t, Stp image b 1 125 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu128 rfl (hc.sub 128 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu128.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu129 := symRun { noAlias := true } (bs 129 3) 0x1000#64 3
theorem u129 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 129) (h0 : Ok (s.getReg .x24 + 8#64)) :
    ∃ t, Stp image b 3 132 [.x5, .x26] s t ∧
      t.getReg .x5 = 1212416#64 ∧
      t.getReg .x26 = 0#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x24 + 8#64 then s.getReg .x25 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu129 rfl (hc.sub 129 3 (by decide)) s hpc (by sr_ev2 cu129.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), fun a => by sr_ev2 cu129.res <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [cu129.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu136 := symRun { noAlias := true } (bs 136 1) 0x1000#64 9
theorem u136 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 136) :
    ∃ t, Stp image b 1 265 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu136 rfl (hc.sub 136 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu136.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu137 := symRun { noAlias := true } (bs 137 3) 0x1000#64 3
theorem u137 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 137) (h0 : Ok (s.getReg .x22 + ((s.getReg .x8) <<< 5))) :
    ∃ t, Stp image b 3 140 [.x5, .x24, .x25] s t ∧
      t.getReg .x5 = (s.getReg .x8) <<< 5 ∧
      t.getReg .x24 = s.getReg .x22 + ((s.getReg .x8) <<< 5) ∧
      t.getReg .x25 = s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 5)) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu137 rfl (hc.sub 137 3 (by decide)) s hpc (by sr_ev2 cu137.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu137.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu140 := symRun { noAlias := true } (bs 140 2) 0x1000#64 2
theorem u140 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 140) (h0 : Ok (s.getReg .x9 + 16#64)) :
    ∃ t, Stp image b 2 (if (s.getReg .x25).toNat < (s.getMem (s.getReg .x9 + 16#64)).toNat then 142 else 168) [.x5] s t ∧
      t.getReg .x5 = s.getMem (s.getReg .x9 + 16#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu140 rfl (hc.sub 140 2 (by decide)) s hpc (by sr_ev2 cu140.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu140.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu142 := symRun { noAlias := true } (bs 142 2) 0x1000#64 2
theorem u142 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 142) (h0 : Ok (s.getReg .x24 + 24#64)) :
    ∃ t, Stp image b 2 (if s.getMem (s.getReg .x24 + 24#64) = 0#64 then 144 else 164) [.x7] s t ∧
      t.getReg .x7 = s.getMem (s.getReg .x24 + 24#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu142 rfl (hc.sub 142 2 (by decide)) s hpc (by sr_ev2 cu142.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu142.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu144 := symRun { noAlias := true } (bs 144 7) 0x1000#64 7
theorem u144 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 144) (h0 : Ok (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 40#64)) (h1 : Ok (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 8#64)) (h2 : Ok (s.getReg .x24 + 8#64)) :
    ∃ t, Stp image b 7 (if (s.getMem (s.getReg .x24 + 8#64)).toNat < (s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 8#64) + s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 40#64)).toNat then 151 else 168) [.x5, .x6, .x7, .x28, .x29] s t ∧
      t.getReg .x5 = s.getMem (s.getReg .x24 + 8#64) ∧
      t.getReg .x6 = s.getReg .x22 + ((s.getReg .x8) <<< 6) ∧
      t.getReg .x7 = s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 8#64) ∧
      t.getReg .x28 = s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 40#64) ∧
      t.getReg .x29 = s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 8#64) + s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 40#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu144 rfl (hc.sub 144 7 (by decide)) s hpc (by sr_ev2 cu144.res; exact ⟨h0, h1, h2⟩), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu144.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu151 := symRun { noAlias := true } (bs 151 3) 0x1000#64 3
theorem u151 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 151) :
    ∃ t, Stp image b 3 (if s.getReg .x5 &&& 1#64 = 0#64 then 155 else 154) [.x6, .x10] s t ∧
      t.getReg .x6 = s.getReg .x5 &&& 1#64 ∧
      t.getReg .x10 = (s.getReg .x5) >>> 1 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu151 rfl (hc.sub 151 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu151.res, E.eval]; exact pcT (by sr_c) rfl rfl

shrincs_block cu154 := symRun { noAlias := true } (bs 154 1) 0x1000#64 9
theorem u154 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 154) :
    ∃ t, Stp image b 1 155 [.x7] s t ∧
      t.getReg .x7 = s.getReg .x28 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu154 rfl (hc.sub 154 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu154.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu155 := symRun { noAlias := true } (bs 155 1) 0x1000#64 9
theorem u155 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 155) :
    ∃ t, Stp image b 1 (if (s.getReg .x10).toNat < (s.getReg .x7).toNat then 159 else 156) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu155 rfl (hc.sub 155 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu155.res, E.eval]; exact pcT (by sr_c) rfl rfl

shrincs_block cu156 := symRun { noAlias := true } (bs 156 3) 0x1000#64 3
theorem u156 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 156) (h0 : Ok (s.getReg .x24 + 8#64)) :
    ∃ t, Stp image b 3 140 [.x5] s t ∧
      t.getReg .x5 = s.getReg .x5 + 1#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x24 + 8#64 then s.getReg .x5 + 1#64 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu156 rfl (hc.sub 156 3 (by decide)) s hpc (by sr_ev2 cu156.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), fun a => by sr_ev2 cu156.res <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [cu156.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu159 := symRun { noAlias := true } (bs 159 3) 0x1000#64 3
theorem u159 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 159) :
    ∃ t, Stp image b 3 162 [.x8, .x9] s t ∧
      t.getReg .x8 = ((s.getReg .x8) <<< 1) + s.getReg .x6 ∧
      t.getReg .x9 = s.getReg .x9 + 64#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu159 rfl (hc.sub 159 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu159.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu163 := symRun { noAlias := true } (bs 163 1) 0x1000#64 9
theorem u163 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 163) :
    ∃ t, Stp image b 1 140 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu163 rfl (hc.sub 163 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu163.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu167 := symRun { noAlias := true } (bs 167 1) 0x1000#64 9
theorem u167 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 167) :
    ∃ t, Stp image b 1 140 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc cu167 rfl (hc.sub 167 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu167.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

end ShrincsGolfCandidate.S2769.Machine.Sr
