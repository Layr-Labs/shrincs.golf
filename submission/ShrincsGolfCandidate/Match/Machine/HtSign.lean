import ShrincsGolfCandidate.Match.Machine.FtsOwner1
import ShrincsGolfCandidate.Match.Machine.HtSignAgain
import ShrincsGolfCandidate.Match.Machine.HtSignStep
import ShrincsGolfCandidate.Match.Machine.HtSignPath
import ShrincsGolfCandidate.Match.Machine.TreeAllAt
import ShrincsGolfCandidate.Match.Machine.TreeLeaf
import ShrincsGolfCandidate.Match.Machine.SgColdLib
import ShrincsGolfCandidate.Match.Machine.SgFieldHyb

section E1HtSignGate

/-!
# Entry and exit of `ht_sign`: `EntrySpec` and `ExitSpec`
-/

namespace ShrincsGolfCandidate.S2769.Machine.HtS.TR

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Tools -/

macro "evr" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval, Result.obligs, Oblig.all,
    Oblig.holds, bv_ofNat_add, BitVec.add_zero, and_true, $ts,*])

/-- Words written to one range. -/
theorem memOne {s t : MachineState} {lo hi : Nat} (hhi : hi < 2 ^ 64) (h : ∀ a : Word, (∀ n : Nat, lo ≤ n → n < hi → a ≠ BitVec.ofNat 64 n) → t.getMem a = s.getMem a) :
    MemEqOutside [(lo, hi)] s t := fun a ha => h a (by rintro n h1 h2 rfl; have := ha _ List.mem_cons_self; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp only at this; omega)

theorem hs_stepsA (i n : Nat) {r : Result} (h : symRun { noAlias := true } (hsC i n) (hsP i) 60 = some r) (hin : i + n ≤ CODE_ht_sign.length) (s : MachineState)
    (hpc : s.pc = hsP i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_SG_ht_sign i n hin) s hpc ho

/-! ### Entry and exit -/

shrincs_block prologue := symRun { noAlias := true } (hsC 0 27) (hsP 0) 60
shrincs_block c20 := symRun {} (hsC 243 2) (hsP 243) 60
shrincs_block c21 := symRun {} CODE_restore SG_PC_restore 60

theorem spk (F k : Nat) : BitVec.ofNat 64 (F + 224) + BitVec.ofNat 64 (18446744073709551392 + k) = BitVec.ofNat 64 (F + k) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_add (n := 64) 18446744073709551392 k, BitVec.ofNat_add (n := 64) F k, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 224),
    show BitVec.ofNat 64 224 + BitVec.ofNat 64 18446744073709551392 = 0#64 by decide, BitVec.zero_add]

theorem beforeScreen {s : MachineState} {F : Nat} (hpc : s.pc = SG_PC_ht_sign) (hF8 : F % 8 = 0) (hF : F + 224 ≤ 2 ^ 24) (h2 : s.getReg .x2 = BitVec.ofNat 64 (F + 224))
    {d : Nat} (hd : d ≤ 6) (hu : s.getMem (BitVec.ofNat 64 0x1118) = BitVec.ofNat 64 d) (hF0 : 0x200000 ≤ F) :
    ∃ t, Steps signImage s 27 27 t ∧ t.pc = hsP 27 ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧ Sv s t F ∧ PT t F d ∧
      RegsPreserved [.x2, .x5, .x6, .x20] s t ∧ MemEqOutside [(F, F + 168)] s t := by
  have ac : ∀ k : Nat, k % 8 = 0 → k < 184 → accessValid (BitVec.ofNat 64 (F + k)) 8 = true := fun k h1 h2 => accN0 (by omega) (by omega)
  have ac0 : accessValid (BitVec.ofNat 64 F) 8 = true := ac 0 rfl (by decide)
  have q0 : ∀ j : Nat, 0 < j → j < 200 → (BitVec.ofNat 64 F = BitVec.ofNat 64 (F + j)) = False := fun j h0 hj => eq_false (ofNat_ne (by omega) (by omega) (by omega))
  have hi64 : F + 168 < 2 ^ 64 := by omega
  have e := spk F
  have q : ∀ i j : Nat, i < 200 → j < 200 → (BitVec.ofNat 64 (F + i) = BitVec.ofNat 64 (F + j) ↔ i = j) := fun i j hi hj =>
    ⟨fun h => by by_contra hne; exact ofNat_ne (by omega) (by omega) (by omega) h, fun h => by rw [h]⟩
  have e0 := e 0; have e1 := e 8; have e2 := e 16; have e3 := e 24; have e4 := e 32; have e5 := e 40; have e6 := e 48; have e7 := e 56; have e8 := e 64; have e9 := e 72
  have e10 := e 80; have e11 := e 88; have e12 := e 96; have e13 := e 104; have e14 := e 112; have e15 := e 120; have e16 := e 128; have e17 := e 136; have e18 := e 144; have e19 := e 160
  simp only [Nat.reduceAdd, Nat.add_zero] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19
  have z : ∀ k : Nat, k < 200 → (4376#64 = BitVec.ofNat 64 (F + k)) = False := fun k hk => eq_false (ofNat_ne (a := 4376) (by decide) (by omega) (by omega))
  have z0 : (4376#64 = BitVec.ofNat 64 F) = False := z 0 (by decide)
  have z' : ∀ k : Nat, k < 200 → (BitVec.ofNat 64 (F + k) = 4376#64) = False := fun k hk => eq_false (ofNat_ne (b := 4376) (by omega) (by decide) (by omega))
  have z0' : (BitVec.ofNat 64 F = 4376#64) = False := z' 0 (by decide)
  have az : accessValid 4376#64 8 = true := by decide
  have hu' : s.getMem 4376#64 = BitVec.ofNat 64 d := hu
  have st := hs_stepsA 0 27 prologue (by decide) s (hpc.trans (by decide)) (by
    simp only [Result.obligs, prologue.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h2, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19]
    simp [ac, ac0, z, z0, z', z0', az])
  refine ⟨_, st, by simp only [Result.toState_pc, prologue.res, E.eval]; decide, ?_, ?_, ?_, SymState.regsPreserved rfl s _, memOne hi64 fun a ha => ?_⟩
  · simp only [Result.toState_getReg, prologue.res, RegFile.get, E.eval, BinOp.eval, h2, e0]
  · intro i hi
    interval_cases i <;>
      simp only [Result.toState_getMem, prologue.res, memEval, Addr.eval, E.eval, BinOp.eval, h2, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19,
        Nat.mul_zero, Nat.add_zero, Nat.reduceMul] <;> simp [q, q0, svR]
  · rw [PT]
    simp only [Result.toState_getMem, prologue.res, memEval, Addr.eval, E.eval, BinOp.eval, h2, e0, e19, hu']
    interval_cases d <;> simp [mnodeA]
  · have k : ∀ n : Nat, n < 168 → a ≠ BitVec.ofNat 64 (F + n) := fun n hn => ha _ (Nat.le_add_right _ _) (Nat.add_lt_add_left hn _)
    have k0 : a ≠ BitVec.ofNat 64 F := k 0 (by decide)
    simp only [Result.toState_getMem, prologue.res, memEval, Addr.eval, E.eval, BinOp.eval, h2, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19]
    simp [k, k0]

theorem exit_run {s0 s : MachineState} {F : Nat} (hpc : s.pc = hsP 243) (hF8 : F % 8 = 0) (hF : F + 224 ≤ 2 ^ 24) (h0 : s0.getReg .x2 = BitVec.ofNat 64 (F + 224))
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (hs : Sv s0 s F) (hr : RegsPreserved (.x2 :: allClob) s0 s) :
    ∃ t, Steps signImage s 17 17 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = s.getReg .x10 ∧ RegsPreserved callerClob s0 t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, st, pt, v5, r1, m1⟩ : ∃ t, Steps signImage s 2 2 t ∧ t.pc = SG_PC_restore ∧ t.getReg .x5 = BitVec.ofNat 64 (F + 224) ∧ RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a :=
    ⟨_, hs_steps 243 2 c20 (by decide) s hpc (by simp [Result.obligs, c20.res, Oblig.all]), by simp only [Result.toState_pc, c20.res, E.eval], by evr [c20.res, h2],
      SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  have h2' : t.getReg .x2 = BitVec.ofNat 64 F := (r1 _ (by decide)).trans h2
  have hs' : Sv s0 t F := fun i hi => (m1 _).trans (hs i hi)
  have g := fun i hi => hs' i hi
  have g0 := g 0 (by decide); have g1 := g 1 (by decide); have g2 := g 2 (by decide); have g3 := g 3 (by decide); have g4 := g 4 (by decide); have g5 := g 5 (by decide)
  have g6 := g 6 (by decide); have g7 := g 7 (by decide); have g8 := g 8 (by decide); have g9 := g 9 (by decide); have g10 := g 10 (by decide); have g11 := g 11 (by decide)
  have g12 := g 12 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12
  have su := symRun_sound c21 codeAt_SG_restore t pt (by
    evr [c21.res, h2']
    repeat' first | trivial | exact accN0 (by omega) (by omega) | refine ⟨?_, ?_⟩)
  have hp : RegsPreserved (.x2 :: .x5 :: svR) t (c21.res.toState t) := SymState.regsPreserved rfl t _
  refine ⟨_, st.trans su, ?_, (hp _ (by decide)).trans (r1 _ (by decide)), ?_, fun a => (SymState.memEq_of_nil rfl t _ a).trans (m1 a)⟩
  · evr [c21.res, h2', g0]; rfl
  · intro r hrc
    by_cases hm : r ∈ Reg.x2 :: svR
    · simp only [svR, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · evr [c21.res, v5, h0]
      · exact absurd (by decide) hrc
      all_goals evr [c21.res, h2', g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12]; rfl
    · have h5 : r ≠ .x5 := by rintro rfl; exact hrc (by decide)
      have hn : r ∉ Reg.x2 :: .x5 :: svR := by simp only [List.mem_cons, not_or] at hm ⊢; exact ⟨hm.1, h5, hm.2⟩
      rw [hp r hn, r1 r (by simpa using h5), hr r ?_]
      revert hrc hm; cases r <;> decide

section Cold

open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe

theorem hs_stepsA_cold (i n : Nat) {r : Result} (h : symRun { noAlias := true } (hsC i n) (hsP i) 60 = some r)
    (hin : i + n ≤ CODE_ht_sign.length) (s : MachineState) (hpc : s.pc = hsP i) (ho : r.obligsSafe s)
    (hcs : symRunConstSafe { noAlias := true } (hsC i n) (hsP i) 60 SymState.init = true := by decide)
    (hcold : coldRangeBool (hsP i) (hsC i n).length = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_cold_sound h (CodeAt.sub codeAt_SG_ht_sign i n hin) s hpc ho hcs hcold

theorem beforeScreen_cold {s : MachineState} {F : Nat} (hpc : s.pc = SG_PC_ht_sign) (hF8 : F % 8 = 0)
    (hFlo : VM_HI ≤ F) (hF : F + 224 ≤ 2 ^ 24) (h2 : s.getReg .x2 = BitVec.ofNat 64 (F + 224))
    {d : Nat} (hd : d ≤ 6) (hu : s.getMem (BitVec.ofNat 64 0x1118) = BitVec.ofNat 64 d) :
    ∃ t, ColdSteps s 27 27 t ∧ t.pc = hsP 27 ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧ Sv s t F ∧ PT t F d ∧
      RegsPreserved [.x2, .x5, .x6, .x20] s t ∧ MemEqOutside [(F, F + 168)] s t := by
  have ac : ∀ k : Nat, k % 8 = 0 → k < 184 → safeAccessValid (BitVec.ofNat 64 (F + k)) 8 = true :=
    fun k h1 h2 => accN0_safe_hi (by omega) (by omega) (by omega)
  have ac0 : safeAccessValid (BitVec.ofNat 64 F) 8 = true := ac 0 rfl (by decide)
  have q0 : ∀ j : Nat, 0 < j → j < 200 → (BitVec.ofNat 64 F = BitVec.ofNat 64 (F + j)) = False := fun j h0 hj => eq_false (ofNat_ne (by omega) (by omega) (by omega))
  have hi64 : F + 168 < 2 ^ 64 := by omega
  have e := spk F
  have q : ∀ i j : Nat, i < 200 → j < 200 → (BitVec.ofNat 64 (F + i) = BitVec.ofNat 64 (F + j) ↔ i = j) := fun i j hi hj =>
    ⟨fun h => by by_contra hne; exact ofNat_ne (by omega) (by omega) (by omega) h, fun h => by rw [h]⟩
  have e0 := e 0; have e1 := e 8; have e2 := e 16; have e3 := e 24; have e4 := e 32; have e5 := e 40; have e6 := e 48; have e7 := e 56; have e8 := e 64; have e9 := e 72
  have e10 := e 80; have e11 := e 88; have e12 := e 96; have e13 := e 104; have e14 := e 112; have e15 := e 120; have e16 := e 128; have e17 := e 136; have e18 := e 144; have e19 := e 160
  simp only [Nat.reduceAdd, Nat.add_zero] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19
  have hF0 : 0x200000 ≤ F := by unfold VM_HI at hFlo; omega
  have z : ∀ k : Nat, k < 200 → (4376#64 = BitVec.ofNat 64 (F + k)) = False := fun k hk => eq_false (ofNat_ne (a := 4376) (by decide) (by omega) (by omega))
  have z0 : (4376#64 = BitVec.ofNat 64 F) = False := z 0 (by decide)
  have z' : ∀ k : Nat, k < 200 → (BitVec.ofNat 64 (F + k) = 4376#64) = False := fun k hk => eq_false (ofNat_ne (b := 4376) (by omega) (by decide) (by omega))
  have z0' : (BitVec.ofNat 64 F = 4376#64) = False := z' 0 (by decide)
  have az : safeAccessValid 4376#64 8 = true := by decide
  have hu' : s.getMem 4376#64 = BitVec.ofNat 64 d := hu
  have st := hs_stepsA_cold 0 27 prologue (by decide) s (hpc.trans (by decide)) (by
    simp only [Result.obligsSafe, prologue.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h2, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19]
    simp [ac, ac0, z, z0, z', z0', az])
  refine ⟨_, st, by simp only [Result.toState_pc, prologue.res, E.eval]; decide, ?_, ?_, ?_, SymState.regsPreserved rfl s _, memOne hi64 fun a ha => ?_⟩
  · simp only [Result.toState_getReg, prologue.res, RegFile.get, E.eval, BinOp.eval, h2, e0]
  · intro i hi
    interval_cases i <;>
      simp only [Result.toState_getMem, prologue.res, memEval, Addr.eval, E.eval, BinOp.eval, h2, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19,
        Nat.mul_zero, Nat.add_zero, Nat.reduceMul] <;> simp [q, q0, svR]
  · rw [PT]
    simp only [Result.toState_getMem, prologue.res, memEval, Addr.eval, E.eval, BinOp.eval, h2, e0, e19, hu']
    interval_cases d <;> simp [mnodeA]
  · have k : ∀ n : Nat, n < 168 → a ≠ BitVec.ofNat 64 (F + n) := fun n hn => ha _ (Nat.le_add_right _ _) (Nat.add_lt_add_left hn _)
    have k0 : a ≠ BitVec.ofNat 64 F := k 0 (by decide)
    simp only [Result.toState_getMem, prologue.res, memEval, Addr.eval, E.eval, BinOp.eval, h2, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19]
    simp [k, k0]

theorem exit_run_cold {s0 s : MachineState} {F : Nat} (hpc : s.pc = hsP 243) (hF8 : F % 8 = 0)
    (hFlo : VM_HI ≤ F) (hF : F + 224 ≤ 2 ^ 24) (h0 : s0.getReg .x2 = BitVec.ofNat 64 (F + 224))
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (hs : Sv s0 s F) (hr : RegsPreserved (.x2 :: allClob) s0 s) :
    ∃ t, ColdSteps s 17 17 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = s.getReg .x10 ∧ RegsPreserved callerClob s0 t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, st, pt, v5, r1, m1⟩ : ∃ t, ColdSteps s 2 2 t ∧ t.pc = SG_PC_restore ∧ t.getReg .x5 = BitVec.ofNat 64 (F + 224) ∧ RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a :=
    ⟨_, hs_steps_cold 243 2 c20 (by decide) s hpc (by simp [Result.obligsSafe, c20.res, Oblig.allSafe]), by simp only [Result.toState_pc, c20.res, E.eval], by evr [c20.res, h2],
      SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  have h2' : t.getReg .x2 = BitVec.ofNat 64 F := (r1 _ (by decide)).trans h2
  have hs' : Sv s0 t F := fun i hi => (m1 _).trans (hs i hi)
  have g := fun i hi => hs' i hi
  have g0 := g 0 (by decide); have g1 := g 1 (by decide); have g2 := g 2 (by decide); have g3 := g 3 (by decide); have g4 := g 4 (by decide); have g5 := g 5 (by decide)
  have g6 := g 6 (by decide); have g7 := g 7 (by decide); have g8 := g 8 (by decide); have g9 := g 9 (by decide); have g10 := g 10 (by decide); have g11 := g 11 (by decide)
  have g12 := g 12 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12
  have su := symRun_cold_sound c21 codeAt_SG_restore t pt (by
    simp only [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, CmpOp.eval,
      bv_ofNat_add, BitVec.add_zero, and_true, c21.res, h2']
    repeat' apply And.intro
    all_goals first | trivial | exact accN0_safe_hi (by omega) (by omega) (by omega)) (by decide +kernel) (by decide +kernel)
  have hp : RegsPreserved (.x2 :: .x5 :: svR) t (c21.res.toState t) := SymState.regsPreserved rfl t _
  refine ⟨_, st.trans su, ?_, (hp _ (by decide)).trans (r1 _ (by decide)), ?_, fun a => (SymState.memEq_of_nil rfl t _ a).trans (m1 a)⟩
  · evr [c21.res, h2', g0]; rfl
  · intro r hrc
    by_cases hm : r ∈ Reg.x2 :: svR
    · simp only [svR, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · evr [c21.res, v5, h0]
      · exact absurd (by decide) hrc
      all_goals evr [c21.res, h2', g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12]; rfl
    · have h5 : r ≠ .x5 := by rintro rfl; exact hrc (by decide)
      have hn : r ∉ Reg.x2 :: .x5 :: svR := by simp only [List.mem_cons, not_or] at hm ⊢; exact ⟨hm.1, h5, hm.2⟩
      rw [hp r hn, r1 r (by simpa using h5), hr r ?_]
      revert hrc hm; cases r <;> decide

end Cold

end TR

theorem entrySpec : EntrySpec := fun _ _ _ hF hpc h2 hd hu => by
  obtain ⟨h1, h3, h4⟩ := hF.num
  exact TR.beforeScreen hpc hF.f8 (by omega) h2 hd hu (by omega)

theorem exitSpec : ExitSpec := fun _ _ _ hF hpc h0 h2 hs hr => by
  obtain ⟨h1, h3, h4⟩ := hF.num
  exact TR.exit_run hpc hF.f8 (by omega) h0 h2 hs hr

theorem entrySpec_cold : EntrySpecCold := fun _ _ _ hF hFlo hpc h2 hd hu => by
  obtain ⟨_, h3, h4⟩ := hF.num
  exact TR.beforeScreen_cold hpc hF.f8 hFlo (by omega) h2 hd hu

theorem exitSpec_cold : ExitSpecCold := fun _ _ _ hF hFlo hpc h0 h2 hs hr => by
  obtain ⟨_, h3, h4⟩ := hF.num
  exact TR.exit_run_cold hpc hF.f8 hFlo (by omega) h0 h2 hs hr

end ShrincsGolfCandidate.S2769.Machine.HtS

end E1HtSignGate

section E1HtSignSib

/-! # the sibling leaf of a layer, words 28 to 87 of `ht_sign` -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-- Registers that a part of a round may change while `LR` holds. -/
def pClob : List Reg := callerClob ++ [.x8, .x9, .x18, .x19, .x26]

theorem LR.keep {s t : MachineState} {F l i H : Nat} {p : HTPos} (h : LR s F l i H p) (hr : RegsPreserved pClob s t) : LR t F l i H p :=
  ⟨(hr _ (by decide)).trans h.x2, (hr _ (by decide)).trans h.x20, (hr _ (by decide)).trans h.x21, (hr _ (by decide)).trans h.x22, (hr _ (by decide)).trans h.x23,
    (hr _ (by decide)).trans h.x25, (hr _ (by decide)).trans h.x27⟩

theorem leaf_lt (p : HTPos) {l : Nat} (hl : l < 4) : p.leafAt l < 1024 := lt_of_lt_of_le (pos_nums p hl).1 (by interval_cases l <;> decide)

theorem Env.same {s t : MachineState} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest} (h : Env s seed t3 gd) (hm : ∀ a, t.getMem a = s.getMem a) : Env t seed t3 gd :=
  h.frame (rs := []) (fun a _ => hm a) (by simp)

theorem Env.mt {s : MachineState} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest} (h : Env s seed t3 gd) {l : Nat} (hl : l < 4) :
    MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l := metaV hl (meta_of_ro h.ro hl)

section
variable {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest} {F l H : Nat}

/-- Words 28 to 53, with `leaf_pos`. -/
theorem start_run {s : MachineState} (hl : l < 4) (hpc : s.pc = hsP 28) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (henv : Env s seed t3 gd) :
    ∃ t, Steps signImage s 33 33 t ∧ t.pc = (if l = 3 then hsP 54 else hsP 152) ∧ LR t F l l 0x100000 gd.pos ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨hlf, hsh, _⟩ := pos_nums gd.pos hl
  obtain ⟨t1, s1, p1, v1, v10, v11, v21, v22, v27, r1, m1⟩ := b1_run hl hpc h20 (henv.mt hl) henv.gd
  obtain ⟨t2, s2, v10', v11', p2, r2, m2⟩ := leafPos_spec codeAt_SG_leaf_pos t1 p1 l _ hl hlf v10 v11
  rw [v1, ret_hsP (by decide)] at p2
  have m2' : ∀ a, t2.getMem a = s.getMem a := fun a => (m2 a (by simp)).trans (m1 a)
  obtain ⟨t3, s3, p3, v23, v24, v25, r3, m3⟩ := b2_run hl p2 (by rw [r2 _ (by decide), r1 _ (by decide), h20]) ((r2 _ (by decide)).trans v27) ((henv.same m2').mt hl) hsh v10' v11'
  refine ⟨t3, (s1.trans s2).trans s3, p3, ⟨?_, ?_, ?_, ?_, v23, v25, ?_⟩, (r1.trans r2 (c := allClob) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide), fun a => (m3 a).trans (m2' a)⟩
  · rw [r3 _ (by decide), r2 _ (by decide), r1 _ (by decide), h2]
  · rw [r3 _ (by decide), r2 _ (by decide), r1 _ (by decide), h20]
  · rw [r3 _ (by decide), r2 _ (by decide), v21]
  · rw [r3 _ (by decide), r2 _ (by decide), v22]
  · rw [r3 _ (by decide), r2 _ (by decide), v27]

/-- `hs_coefs`: the coefficients of the group of the leaf, to `dst`. -/
def coR (F d : Nat) : List (Nat × Nat) := [(0x1000, 0x1040), (0x4000, 0x41a0), (d, d + 808), (F - 80, F)]

theorem coef_run {t : MachineState} {ret : Word} {dst : Word} (hi : ret &&& ~~~1#64 = ret) (hF : Fr F) (hl : l < 4) (hd : CBuf dst) (h : LR t F l l H gd.pos) (henv : Env t seed t3 gd) (hpc : t.pc = SG_PC_hs_coefs)
    (h1 : t.getReg .x1 = ret) (h14 : t.getReg .x14 = dst) :
    SimRun signImage t (coefsM seed l (htTree l gd.pos.nat) (gd.pos.leafAt l / 12)) 210009 (fun u cs c =>
      u.pc = ret ∧ RegsPreserved callerClob t u ∧ MemEqOutside (coR F dst.toNat) t u ∧ CoefAt u dst cs ∧ Cost c 210009 13) := by
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hf8 := hF.f8
  have hlfN := (pos_nums gd.pos hl).1
  obtain ⟨t1, s1, p1, v10, v11, v12, v13, r1, m1⟩ := b8_run hpc hl (leaf_lt gd.pos hl) h.x20 h.x21 h.x22 h.x27 (henv.mt hl)
  have x2 : (t1.getReg .x2).toNat = F := by rw [r1 _ (by decide), h.x2, bv_ofNat_toNat_of_lt (by omega)]
  refine srun s1 ((coefs_spec fieldSG t1 p1 seed l _ _ dst hl (by unfold nGrps; omega) hd (by unfold StackOK MEMORY_BYTES; rw [x2]; omega) (henv.same m1).seed
    v10 v11 v12 v13 ((r1 _ (by decide)).trans h14)).conseq le_rfl ?_) (by omega)
  rintro u cs c ⟨⟨pu, ru, mu⟩, hcs, _, hc⟩ _
  rw [r1 _ (by decide), h1, hi] at pu
  rw [stk, x2] at mu
  exact ⟨pu, r1.trans ru (by decide) (fun _ h => h), fun a ha => (mu a ha).trans (m1 a), hcs, cost_mono (cost_pre hc) (by omega) le_rfl⟩

theorem node_val {nd : Node} (h : InMerkle nd) : (nodeLo0 nd).toNat + (nodeLo1 nd).toNat * 2 ^ 64 = nd.toNat := by
  simp only [nodeLo0, nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  simp only [InMerkle, MERKLE_RADIX, HI_A] at h
  omega

theorem cT_bd (hl : l < 4) : 0 < htCarryT l ∧ htCarryT l < 2 ^ 63 := by interval_cases l <;> decide


/-- Carry input obtained from the selected tree, including on a cache hit. -/
theorem sibling_at {s : MachineState} {heap : Word} {q : VT × VT}
    (p : HTPos) (hl : l < 4) (h : PairAt s heap (htShape l) q) :
    NodeAt s (heap + BitVec.ofNat 64 (32 * (lfN l (p.leafAt l) ^^^ 1))) (sibling p l q) ∧
    InMerkle (sibling p l q) := by
  obtain ⟨hlf,_,_,_,_,hn,_⟩ := pos_nums p hl
  obtain ⟨he,hw,len⟩ := route_ok l hl _ hlf
  have pos : 0 < (leafRoute l (p.leafAt l)).length := by unfold nP at hn; omega
  have H := open_at h he (by rintro e; simp [e] at pos)
  rw [hw] at H
  refine ⟨by simpa only [sibling,authPath,pow_zero,Nat.div_one] using H.sib 0 pos, H.mer _ ?_⟩
  unfold sibling authPath
  rw [List.getD_eq_getElem _ _ (by rw [H.len]; exact pos)]
  exact List.getElem_mem _

structure Sib (s : MachineState) (p : HTPos) (F l : Nat) (up : Node) : Prop where
  lr : LR s F l l (topH l) p
  mer : InMerkle up
  nd : NodeAt s (BitVec.ofNat 64 (F + 168)) up
  rem : W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) (auth0Strip l up).1

/-- Cold `start_run` (`hsP 28..53` + `SgColdLib.leafPos_cold`). -/
theorem start_run_cold {s : MachineState} (hl : l < 4) (hpc : s.pc = hsP 28) (h2 : s.getReg .x2 = BitVec.ofNat 64 F)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (henv : Env s seed t3 gd) :
    ∃ t, HybridSafe.ColdSteps s 33 33 t ∧ t.pc = (if l = 3 then hsP 54 else hsP 152) ∧ LR t F l l 0x100000 gd.pos ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨hlf, hsh, _⟩ := pos_nums gd.pos hl
  obtain ⟨t1, s1, p1, v1, v10, v11, v21, v22, v27, r1, m1⟩ := b1_run_cold hl hpc h20 (henv.mt hl) henv.gd
  obtain ⟨t2, s2, v10', v11', p2, r2, m2⟩ := SgColdLib.leafPos_cold t1 p1 l _ hl hlf v10 v11
  rw [v1, ret_hsP (by decide)] at p2
  have m2' : ∀ a, t2.getMem a = s.getMem a := fun a => (m2 a (by simp)).trans (m1 a)
  obtain ⟨t3, s3, p3, v23, v24, v25, r3, m3⟩ := b2_run_cold hl p2 (by rw [r2 _ (by decide), r1 _ (by decide), h20]) ((r2 _ (by decide)).trans v27) ((henv.same m2').mt hl) hsh v10' v11'
  refine ⟨t3, (s1.trans s2).trans s3, p3, ⟨?_, ?_, ?_, ?_, v23, v25, ?_⟩, (r1.trans r2 (c := allClob) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide), fun a => (m3 a).trans (m2' a)⟩
  · rw [r3 _ (by decide), r2 _ (by decide), r1 _ (by decide), h2]
  · rw [r3 _ (by decide), r2 _ (by decide), r1 _ (by decide), h20]
  · rw [r3 _ (by decide), r2 _ (by decide), v21]
  · rw [r3 _ (by decide), r2 _ (by decide), v22]
  · rw [r3 _ (by decide), r2 _ (by decide), v27]

/-- Hybrid `TopRun` `coef_run` (`b8_run_cold` + `SgFieldHyb.coefs_top`). -/
theorem coef_run_top {t : MachineState} {ret : Word} {dst : Word} (hi : ret &&& ~~~1#64 = ret)
    (hF : Fr F) (hFlo : VmSafe.VM_HI + 80 ≤ F) (hl : l < 4) (hd : CBuf dst) (h : LR t F l l H gd.pos)
    (henv : Env t seed t3 gd) (hpc : t.pc = SG_PC_hs_coefs) (h1 : t.getReg .x1 = ret) (h14 : t.getReg .x14 = dst) :
    HybridSafe.TopRun t (coefsM seed l (htTree l gd.pos.nat) (gd.pos.leafAt l / 12)) (SgFieldHyb.COEFS_STEPS_TOP + 210) (fun u cs c =>
      u.pc = ret ∧ RegsPreserved callerClob t u ∧ MemEqOutside (coR F dst.toNat) t u ∧ CoefAt u dst cs ∧
      Cost c (SgFieldHyb.COEFS_CYC_TOP + 210) 13) := by
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hf8 := hF.f8
  have hlfN := (pos_nums gd.pos hl).1
  obtain ⟨t1, s1, p1, v10, v11, v12, v13, r1, m1⟩ := b8_run_cold hpc hl (leaf_lt gd.pos hl) h.x20 h.x21 h.x22 h.x27 (henv.mt hl)
  have x2 : (t1.getReg .x2).toNat = F := by rw [r1 _ (by decide), h.x2, bv_ofNat_toNat_of_lt (by omega)]
  have hrun := SgFieldHyb.coefs_top t1 p1 seed l _ _ dst hl (by unfold nGrps; omega) hd
    (by unfold StackOK MEMORY_BYTES; rw [x2]; omega) (Or.inr (by rw [x2]; exact hFlo)) (henv.same m1).seed
    v10 v11 v12 v13 ((r1 _ (by decide)).trans h14)
  refine (HybridSafe.TopRun.steps_then s1 hrun).conseq (by omega) ?_
  rintro u cs c ⟨c0, c1, _, hc0c, hc0b, _, ⟨⟨pu, ru, mu⟩, hcs, _, hc⟩, _, rfl⟩ _
  rw [r1 _ (by decide), h1, hi] at pu
  rw [stk, x2] at mu
  refine ⟨pu, r1.trans ru (by decide) (fun _ h => h), fun a ha => (mu a ha).trans (m1 a), hcs, ?_⟩
  simp only [Cost, ExecCost.add, hc0b, Nat.zero_add] at hc ⊢
  exact ⟨by omega, hc.2⟩

end

end ShrincsGolfCandidate.S2769.Machine.HtS

end E1HtSignSib

section E1HtSignCtr

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

structure Got (s : MachineState) (l ctr : Nat) (ds : List Nat) : Prop where
  ctr : s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 ctr
  wd : WDigs s ds (htL l)
  lt : ∀ c, ds.getD c 0 < htW l
def ag0R : List (Nat × Nat) := [(0x1000, 0x1060), (0x1070, 0x1078)]
shrincs_block c1 := symRun {} (hsC 130 19) (hsP 130) 60
shrincs_block c2 := symRun {} (hsC 150 2) (hsP 150) 60
shrincs_block b9 := symRun {} (hsC 202 5) (hsP 202) 60

/-- Words 130 to 148: the input of the message call of layer 0, counter 0. The program leaves out the high bits of the pair, which are 0. -/
theorem c1_run {s : MachineState} {tree lf F : Nat} {msg : Node × Node} (hpc : s.pc = hsP 130) (hlf : lf < 1024) (hF8 : F % 8 = 0) (hF : F + 224 ≤ 2 ^ 24)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree) (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (hm : FM s F msg)
    (ka : InMerkle msg.1) (kb : InMerkle msg.2) :
    ∃ t, Steps signImage s 19 19 t ∧ t.pc = hsP 149 ∧ t.getReg .x5 = 0#64 ∧ t.getReg .x10 = 0x1000#64 ∧ t.getReg .x11 = 64#64 ∧ t.getReg .x12 = 0x1040#64 ∧
      (∀ j < 8, t.getMem (0x1000#64 + BitVec.ofNat 64 (8 * j)) = if j = 0 then BitVec.ofNat 64 (TAG_H_WOTS + (0 % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 +
          nodeHiBit msg.1 * 2 ^ 48 + nodeHiBit msg.2 * 2 ^ 49)
        else if j = 1 then BitVec.ofNat 64 tree else if j = 2 then nodeLo0 msg.1 else if j = 3 then nodeLo1 msg.1 else if j = 4 then nodeLo0 msg.2 else if j = 5 then nodeLo1 msg.2 else 0) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x29, .x30] s t ∧ MemEqOutside [(0x1000, 0x1040)] s t := by
  have e12 := shlN (a := lf) (k := 12) (by decide) (by omega)
  have ew : TAG_H_WOTS + (0 % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 + nodeHiBit msg.1 * 2 ^ 48 + nodeHiBit msg.2 * 2 ^ 49 = lf * 2 ^ 12 + 4 := by
    rw [merkle_hiBit_zero ka, merkle_hiBit_zero kb, Nat.mod_eq_of_lt (by omega : lf < 4096)]; unfold TAG_H_WOTS; omega
  have eo : BitVec.ofNat 64 lf <<< 12 ||| 4#64 = BitVec.ofNat 64 (lf * 4096 + 4) := by
    rw [BitVec.or_comm, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_or_shift_eq_add (by omega) (by decide) (by omega)]; congr 1; omega
  refine ⟨_, hs_steps 130 19 c1 (by decide) s hpc ?_, by simp only [Result.toState_pc, c1.res, E.eval]; decide, rfl, rfl, rfl, rfl, fun j hj => ?_, SymState.regsPreserved rfl s _,
    memOne (by decide) fun x hx => ?_⟩
  · ev [c1.res, h2]
    exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩
  · rw [ew]
    interval_cases j <;> ev [c1.res, h2, h21, h22, sh4, hm.a0, hm.a1, hm.b0, hm.b1] <;> first | exact eo | simp
  · have k : ∀ n : Nat, 0x1000 ≤ n → n < 0x1040 → x ≠ BitVec.ofNat 64 n := hx
    ev [c1.res, h2, h21, h22]
    simp [k]

theorem b9_run {s : MachineState} (hpc : s.pc = hsP 202) (h20 : s.getReg .x20 = BitVec.ofNat 64 0) :
    ∃ t, Steps signImage s 5 5 t ∧ t.pc = hsP 207 ∧ t.getMem (BitVec.ofNat 64 0x1070) = s.getReg .x18 ∧ RegsPreserved [.x5, .x6] s t ∧ MemEqOutside [(0x1070, 0x1078)] s t := by
  have e4 := shlN (a := 0) (k := 3) (by decide) (by decide)
  refine ⟨_, hs_steps 202 5 b9 (by decide) s hpc ?_, by simp only [Result.toState_pc, b9.res, E.eval]; decide, ?_, SymState.regsPreserved rfl s _, memOne (by decide) fun a ha => ?_⟩
  all_goals ev [b9.res, h20, sh3, e4, Nat.zero_mul, Nat.zero_add]
  · exact accN0 (by decide) (by decide)
  · exact if_pos trivial
  · rw [if_neg (ha _ (by decide) (by decide))]

/-- Words 130 to 151 and 202 to 206: the message call of the accepted pair `msg` once more (`againS0`), counter 0 to `ADDR_CTRS`; the word `ds` stays. -/
def Ag0Spec : Prop := ∀ (s : MachineState) (gd : GoodDigest) (msg : Node × Node) (F : Nat) (ds : List Nat), Fr F → s.pc = hsP 130 →
  FM s F msg → InMerkle msg.1 → InMerkle msg.2 → LR s F 0 0 (topH 0) gd.pos → WDigs s ds (htL 0) → (∀ c, ds.getD c 0 < htW 0) →
  SimRun signImage s (againS0 gd.pos msg) 30 (fun t _ c => t.pc = hsP 207 ∧ LR t F 0 0 (topH 0) gd.pos ∧ Got t 0 0 ds ∧
    RegsPreserved allClob s t ∧ MemEqOutside ag0R s t ∧ Cost c 30 1)
theorem ag0_spec : Ag0Spec := by
  intro s gd msg F ds hF hpc hfm ka kb sb hwd hlt
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hf8 := hF.f8
  have hlf := leaf_lt gd.pos (l := 0) (by decide)
  obtain ⟨u, s1, p1, v5, v10, v11, v12, hw, r1, m1⟩ := c1_run hpc hlf hf8 (by omega) sb.x2 sb.x21 sb.x22 hfm ka kb
  have hf : fetch signImage u = some (.base .ECALL) := by rw [CodeAt.fetch_at codeAt_SG_ht_sign 149 0x00000073#32 rfl u p1, decode_ecall]
  have hva : hashArgumentsValid u = true := hashArgumentsValid_of u _ _ 1 v10 v11 v12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = wireHWots 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) 0 msg.1 msg.2 := by
    unfold wireHWots
    exact hashInput_eq_mkQuery u _ 1 le_rfl _ v10 v11 (by decide) (by decide) hw
  have q := ((SimRun.of_hash hf v5 hva hq).map fun _ => ())
  rw [map_eq_bind_pure_comp] at q
  unfold againS0
  refine srun (m := 8) s1 ?_ (by omega)
  refine (q.then_steps_var (M := 7) ?_).conseq le_rfl (fun _ _ _ h _ => h)
  rintro _ _ _ ⟨ans, ⟨rfl, rfl⟩, rfl⟩ _
  have hwo : MemEqOutside [(0x1040, 0x1060)] u (writeHash u ans) := fun x hx => by
    have hx := hx (0x1040, 0x1060) (List.mem_cons_self ..)
    apply writeHash_getMem_ne <;> rw [v12] <;> rintro rfl <;> revert hx <;> decide
  have hzp : (writeHash u ans).pc = hsP 150 := by rw [writeHash_pc, p1]; decide
  have hzr : ∀ r, (writeHash u ans).getReg r = u.getReg r := writeHash_getReg u ans
  generalize writeHash u ans = z at *
  have s2 : Steps signImage z 2 2 (c2.res.toState z) := hs_steps 150 2 c2 (by decide) z hzp (by simp [Result.obligs, c2.res, Oblig.all])
  have p2 : (c2.res.toState z).pc = hsP 202 := by simp only [Result.toState_pc, c2.res, E.eval]; decide
  have v18 : (c2.res.toState z).getReg .x18 = 0#64 := rfl
  have r2 : RegsPreserved [.x18] z (c2.res.toState z) := SymState.regsPreserved rfl z _
  have m2 : ∀ x, (c2.res.toState z).getMem x = z.getMem x := SymState.memEq_of_nil rfl z _
  generalize c2.res.toState z = w at *
  have rz : RegsPreserved [] u z := fun r _ => hzr r
  have R1 : RegsPreserved pClob s w := (r1.trans rz (c := pClob) (by decide) (by decide)).trans r2 (fun _ h => h) (by decide)
  obtain ⟨t, s3, p3, c3, r3, m3⟩ := b9_run p2 (sb.keep R1).x20
  have R : RegsPreserved pClob s t := R1.trans r3 (fun _ h => h) (by decide)
  have M : MemEqOutside ag0R s t := fun x hx => by
    unfold ag0R at hx; rngat hx
    rw [m3 x (by rng; omega), m2, hwo x (by rng; omega), m1 x (by rng; omega)]
  refine ⟨7, 7, t, by omega, s2.trans s3, p3, sb.keep R, ⟨?_, ?_, hlt⟩, R.mono (by decide), M, ?_⟩
  · rw [ctr_addr, show 0x1070 + 8 * 0 = 0x1070 from rfl, c3, v18]
  · exact wdigs_frame M hwd (by decide) (by unfold ag0R; rng; omega)
  · have : (wireHWots 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) 0 msg.1 msg.2).blocks = 1 := mkQuery_blocks _ _ _
    simp only [Cost, ExecCost.add, this]; omega

section Hyb

open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe

theorem c1_run_cold {s : MachineState} {tree lf F : Nat} {msg : Node × Node} (hpc : s.pc = hsP 130) (hlf : lf < 1024) (hF8 : F % 8 = 0)
    (hFlo : VM_HI ≤ F) (hF : F + 224 ≤ 2 ^ 24) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (hm : FM s F msg) (ka : InMerkle msg.1) (kb : InMerkle msg.2) :
    ∃ t, ColdSteps s 19 19 t ∧ t.pc = hsP 149 ∧ t.getReg .x5 = 0#64 ∧ t.getReg .x10 = 0x1000#64 ∧ t.getReg .x11 = 64#64 ∧ t.getReg .x12 = 0x1040#64 ∧
      (∀ j < 8, t.getMem (0x1000#64 + BitVec.ofNat 64 (8 * j)) = if j = 0 then BitVec.ofNat 64 (TAG_H_WOTS + (0 % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 +
          nodeHiBit msg.1 * 2 ^ 48 + nodeHiBit msg.2 * 2 ^ 49)
        else if j = 1 then BitVec.ofNat 64 tree else if j = 2 then nodeLo0 msg.1 else if j = 3 then nodeLo1 msg.1 else if j = 4 then nodeLo0 msg.2 else if j = 5 then nodeLo1 msg.2 else 0) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x29, .x30] s t ∧ MemEqOutside [(0x1000, 0x1040)] s t := by
  have e12 := shlN (a := lf) (k := 12) (by decide) (by omega)
  have ew : TAG_H_WOTS + (0 % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 + nodeHiBit msg.1 * 2 ^ 48 + nodeHiBit msg.2 * 2 ^ 49 = lf * 2 ^ 12 + 4 := by
    rw [merkle_hiBit_zero ka, merkle_hiBit_zero kb, Nat.mod_eq_of_lt (by omega : lf < 4096)]; unfold TAG_H_WOTS; omega
  have eo : BitVec.ofNat 64 lf <<< 12 ||| 4#64 = BitVec.ofNat 64 (lf * 4096 + 4) := by
    rw [BitVec.or_comm, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_or_shift_eq_add (by omega) (by decide) (by omega)]; congr 1; omega
  refine ⟨_, hs_steps_cold 130 19 c1 (by decide) s hpc ?_, by simp only [Result.toState_pc, c1.res, E.eval]; decide, rfl, rfl, rfl, rfl, fun j hj => ?_, SymState.regsPreserved rfl s _,
    memOne (by decide) fun x hx => ?_⟩
  · simp only [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, CmpOp.eval,
      bv_ofNat_add, BitVec.add_zero, and_true, c1.res, h2]
    exact ⟨accN0_safe_hi (by omega) (by omega) (by omega), accN0_safe_hi (by omega) (by omega) (by omega),
           accN0_safe_hi (by omega) (by omega) (by omega), accN0_safe_hi (by omega) (by omega) (by omega)⟩
  · rw [ew]
    interval_cases j <;> ev [c1.res, h2, h21, h22, sh4, hm.a0, hm.a1, hm.b0, hm.b1] <;> first | exact eo | simp
  · have k : ∀ n : Nat, 0x1000 ≤ n → n < 0x1040 → x ≠ BitVec.ofNat 64 n := hx
    ev [c1.res, h2, h21, h22]
    simp [k]

theorem b9_run_cold {s : MachineState} (hpc : s.pc = hsP 202) (h20 : s.getReg .x20 = BitVec.ofNat 64 0) :
    ∃ t, ColdSteps s 5 5 t ∧ t.pc = hsP 207 ∧ t.getMem (BitVec.ofNat 64 0x1070) = s.getReg .x18 ∧ RegsPreserved [.x5, .x6] s t ∧ MemEqOutside [(0x1070, 0x1078)] s t := by
  have e4 := shlN (a := 0) (k := 3) (by decide) (by decide)
  refine ⟨_, hs_steps_cold 202 5 b9 (by decide) s hpc ?_, by simp only [Result.toState_pc, b9.res, E.eval]; decide, ?_, SymState.regsPreserved rfl s _, memOne (by decide) fun a ha => ?_⟩
  · simp only [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, CmpOp.eval,
      bv_ofNat_add, BitVec.add_zero, and_true, b9.res, h20, sh3, e4, Nat.zero_mul, Nat.zero_add]
    exact accN0_safe_lo (by decide) (by unfold VM_LO; decide)
  all_goals ev [b9.res, h20, sh3, e4, Nat.zero_mul, Nat.zero_add]
  · exact if_pos trivial
  · rw [if_neg (ha _ (by decide) (by decide))]

def Ag0SpecTop : Prop := ∀ (s : MachineState) (gd : GoodDigest) (msg : Node × Node) (F : Nat) (ds : List Nat),
  Fr F → VM_HI ≤ F → s.pc = hsP 130 →
  FM s F msg → InMerkle msg.1 → InMerkle msg.2 → LR s F 0 0 (topH 0) gd.pos → WDigs s ds (htL 0) → (∀ c, ds.getD c 0 < htW 0) →
  TopRun s (againS0 gd.pos msg) 570 (fun t _ c => t.pc = hsP 207 ∧ LR t F 0 0 (topH 0) gd.pos ∧ Got t 0 0 ds ∧
    RegsPreserved allClob s t ∧ MemEqOutside ag0R s t ∧ Cost c 570 1)

theorem ag0_spec_top : Ag0SpecTop := by
  intro s gd msg F ds hF hFlo hpc hfm ka kb sb hwd hlt
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hf8 := hF.f8
  have hlf := leaf_lt gd.pos (l := 0) (by decide)
  obtain ⟨u, s1, p1, v5, v10, v11, v12, hw, r1, m1⟩ := c1_run_cold hpc hlf hf8 hFlo (by omega) sb.x2 sb.x21 sb.x22 hfm ka kb
  have hf : fetch signImage u = some (.base .ECALL) := by rw [CodeAt.fetch_at codeAt_SG_ht_sign 149 0x00000073#32 rfl u p1, decode_ecall]
  have hva : hashArgumentsValid u = true := hashArgumentsValid_of u _ _ 1 v10 v11 v12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hsh : SafeHash u := by simp [SafeHash, v10, v11, v12]; decide
  have hcold : ColdPC u.pc := by rw [p1]; unfold ColdPC; decide
  have hq : hashInput u = wireHWots 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) 0 msg.1 msg.2 := by
    unfold wireHWots
    exact hashInput_eq_mkQuery u _ 1 le_rfl _ v10 v11 (by decide) (by decide) hw
  have hblocks : (wireHWots 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) 0 msg.1 msg.2).blocks = 1 := mkQuery_blocks _ _ _
  have q := (TopRun.of_hash hf v5 hva hsh hcold hq).map (fun _ => ())
  rw [map_eq_bind_pure_comp] at q
  unfold againS0
  have hmid := q.then_steps_var (M := 7) (Q := fun t _ c => t.pc = hsP 207 ∧ LR t F 0 0 (topH 0) gd.pos ∧ Got t 0 0 ds ∧
    RegsPreserved allClob s t ∧ MemEqOutside ag0R s t ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + 171 ∧ c.blocks = 1) ?_
  · refine (TopRun.steps_then s1 hmid).conseq (by decide) ?_
    rintro t _ c ⟨c0, c1, _, hc0c, hc0b, _, ⟨h1, h2, h3, h4, h5, hc1c, hc1b⟩, _, rfl⟩ _
    exact ⟨h1, h2, h3, h4, h5, by simp only [Cost, ExecCost.add, hc0b, hc1b, Nat.zero_add] at *; omega⟩
  · rintro _ _ c1 ⟨ans, ⟨rfl, _, hc1c, hc1b, _⟩, rfl⟩ _
    have hwo : MemEqOutside [(0x1040, 0x1060)] u (writeHash u ans) := fun x hx => by
      have hx := hx (0x1040, 0x1060) (List.mem_cons_self ..)
      apply writeHash_getMem_ne <;> rw [v12] <;> rintro rfl <;> revert hx <;> decide
    have hzp : (writeHash u ans).pc = hsP 150 := by rw [writeHash_pc, p1]; decide
    have hzr : ∀ r, (writeHash u ans).getReg r = u.getReg r := writeHash_getReg u ans
    generalize writeHash u ans = z at *
    have s2 : ColdSteps z 2 2 (c2.res.toState z) := hs_steps_cold 150 2 c2 (by decide) z hzp (by simp [Result.obligsSafe, c2.res, Oblig.allSafe])
    have p2 : (c2.res.toState z).pc = hsP 202 := by simp only [Result.toState_pc, c2.res, E.eval]; decide
    have v18 : (c2.res.toState z).getReg .x18 = 0#64 := rfl
    have r2 : RegsPreserved [.x18] z (c2.res.toState z) := SymState.regsPreserved rfl z _
    have m2 : ∀ x, (c2.res.toState z).getMem x = z.getMem x := SymState.memEq_of_nil rfl z _
    generalize c2.res.toState z = w at *
    have rz : RegsPreserved [] u z := fun r _ => hzr r
    have R1 : RegsPreserved pClob s w := (r1.trans rz (c := pClob) (by decide) (by decide)).trans r2 (fun _ h => h) (by decide)
    obtain ⟨t, s3, p3, c3, r3, m3⟩ := b9_run_cold p2 (sb.keep R1).x20
    have R : RegsPreserved pClob s t := R1.trans r3 (fun _ h => h) (by decide)
    have M : MemEqOutside ag0R s t := fun x hx => by
      unfold ag0R at hx; rngat hx
      rw [m3 x (by rng; omega), m2, hwo x (by rng; omega), m1 x (by rng; omega)]
    refine ⟨7, 7, t, le_rfl, s2.trans s3, fun _ _ _ hcle => ⟨p3, sb.keep R, ⟨?_, ?_, hlt⟩, R.mono (by decide), M, ?_, ?_⟩⟩
    · rw [ctr_addr, show 0x1070 + 8 * 0 = 0x1070 from rfl, c3, v18]
    · exact wdigs_frame M hwd (by decide) (by unfold ag0R; rng; omega)
    · simp only [ExecCost.add, hc1b, hblocks, Nat.add_zero] at *; omega
    · simp only [ExecCost.add, hc1b, hblocks, Nat.add_zero]

end Hyb

end ShrincsGolfCandidate.S2769.Machine.HtS

end E1HtSignCtr

section E1HtSignTop3

/-! # layer 3 is opened, words 231 to 242 of `ht_sign` -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block d0 := symRun {} (hsC 231 2) (hsP 231) 60
shrincs_block d1 := symRun {} (hsC 235 3) (hsP 235) 60
shrincs_block d2 := symRun {} (hsC 238 4) (hsP 238) 60

theorem d0_run {s : MachineState} (hpc : s.pc = hsP 231) : ∃ t, Steps signImage s 2 2 t ∧ t.pc = hsP 235 ∧
    t.getReg .x20 = BitVec.ofNat 64 3 ∧ RegsPreserved [.x20] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, hs_steps 231 2 d0 (by decide) s hpc (by simp [Result.obligs, d0.res, Oblig.all]), rfl, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem d1_run {s : MachineState} (hpc : s.pc = hsP 235) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * 3)) (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * 3)) 3) :
    ∃ t, Steps signImage s 3 3 t ∧ t.pc = SG_PC_ht_open3 ∧ t.getReg .x1 = hsP 238 ∧ t.getReg .x10 = s.getReg .x22 ∧ t.getReg .x11 = BitVec.ofNat 64 (slotA (1 + htChainOff 3)) ∧
      RegsPreserved [.x1, .x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have m3 := mv.chn
  simp only [bv_ofNat_add] at m3
  refine ⟨_, hs_steps 235 3 d1 (by decide) s hpc ?_, by simp only [Result.toState_pc, d1.res, E.eval], rfl, rfl, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · ev [d1.res, h27]; exact accN0 (by omega) (by omega)
  · ev [d1.res, h27, m3]

theorem d2_run {s : MachineState} (hpc : s.pc = hsP 238) : ∃ t, Steps signImage s 4 4 t ∧ t.pc = SG_PC_hs_path ∧ t.getReg .x1 = hsP 242 ∧ t.getReg .x10 = BitVec.ofNat 64 3 ∧
    t.getReg .x11 = s.getReg .x25 ∧ t.getReg .x12 = s.getReg .x23 ∧ RegsPreserved [.x1, .x10, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, hs_steps 238 4 d2 (by decide) s hpc (by simp [Result.obligs, d2.res, Oblig.all]), by simp only [Result.toState_pc, d2.res, E.eval], rfl, rfl, rfl, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem digs_lt {l : Nat} {ds : List Nat} (hl : l < 4) (h : WotsOK l ds) (c : Nat) : ds.getD c 0 < htW l := by
  rw [List.getD_eq_getElem?_getD]
  rcases lt_or_ge c ds.length with hc | hc
  · rw [List.getElem?_eq_getElem hc]; exact h.2.1 _ (List.getElem_mem hc)
  · rw [List.getElem?_eq_none hc]; interval_cases l <;> decide

def topR (p : HTPos) (F : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x1a38, 0x1a40), (slotA (1 + htChainOff 3), slotA 133), (mnodeA (laySlot p 3), mnodeA 37), (0x4000, 0x41a0), (0x6000, 0x6328), (F - 304, F), (F + 160, F + 168)]

structure Ready (s : MachineState) (t3 : Scheme.Top) (p : HTPos) (F : Nat) (ds : List Nat) : Prop where
  got : Got s 3 0 ds
  rem : W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * (3 + 1))) (auth0Strip 3 (sibling p 3 t3.pair)).1
  pt : PT s F (laySlot p 3)

/-! Stop the last opening at the return from the path writer. Word 242
belongs to the successful pack path. -/
def UntilPackSpec : Prop := ∀ (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) (F : Nat) (ds : List Nat), Fr F → 0xfcfb00 + 304 ≤ F → SparseCacheAt s t3 → s.pc = hsP 231 → Env s seed t3 gd →
  LR s F 3 4 (topH 3) gd.pos → Ready s t3 gd.pos F ds →
  SimRun signImage s (signTopM seed t3 gd.pos ds) 90000 (fun t o c => t.pc = hsP 242 ∧ LayerInMem t gd.pos 3 o ∧
    RegsPreserved allClob s t ∧ MemEqOutside (topR gd.pos F) s t ∧ Cost c 90000 154)
theorem untilPack (img : CodeAt signImage SG_PC_hs_path pathCode) (hopens : SparseOpenSpec) : UntilPackSpec := by
  intro s seed t3 gd F ds hF lo cache hpc henv hr hw
  have hl4 : 3 < 4 := by decide
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hf8 := hF.f8
  obtain ⟨o1, o2, o3⟩ := off_nums hl4
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := rgn gd.pos hl4
  have e37 : pEnd gd.pos 3 = 37 := (pos_nums gd.pos hl4).2.2.2.2.2.2.2.2.1 rfl
  have hlfN := (pos_nums gd.pos hl4).1
  have eF : (BitVec.ofNat 64 F).toNat = F := bv_ofNat_toNat_of_lt (by omega)
  obtain ⟨t1, s1, p1, v20, r1, m1⟩ := d0_run hpc
  have E1 := henv.same m1
  have M1 : MemEqOutside [] s t1 := fun a _ => m1 a
  have lr1 : LR t1 F 3 3 (topH 3) gd.pos := ⟨(r1 _ (by decide)).trans hr.x2, v20, (r1 _ (by decide)).trans hr.x21, (r1 _ (by decide)).trans hr.x22, (r1 _ (by decide)).trans hr.x23,
    (r1 _ (by decide)).trans hr.x25, (r1 _ (by decide)).trans hr.x27⟩
  rw [signTopM]
  obtain ⟨t4, s4, p4, v1', v10, v11, r4, m4⟩ := d1_run p1 lr1.x27 (E1.mt hl4)
  have M4 : MemEqOutside [] t1 t4 := fun a _ => m4 a
  have lr4 := lr1.keep (r4.mono (by decide))
  have x2 : (t4.getReg .x2).toNat = F := by rw [lr4.x2, eF]
  have hop := hopens t4 t3 (gd.pos.leafAt 3) ds p4 hlfN
    (cache.frame fun a _ => (m4 a).trans (m1 a)) hw.got.lt
    (wdigs_frame M4 (wdigs_frame M1 hw.got.wd (by decide) (by simp)) (by decide) (by simp))
    (by unfold StackOK MEMORY_BYTES; rw [x2]; omega) (by omega) (v10.trans lr1.x22) v11
  refine srun (s1.trans s4) (m := 39200) (sbind (m₂ := 140) hop ?_ (by decide)) (by decide)
  rintro t5 ch c5 ⟨⟨p5, r5, m5⟩, hch, k5⟩
  rw [v1', ret_hsP (by decide)] at p5
  simp only [stk, x2] at m5
  have E5 := (E1.same m4).frame m5 (by rng; unfold Free; simp only; omega)
  have lr5 := lr4.keep (r5.mono (by decide))
  obtain ⟨t6, s6, p6, v1'', w10, w11, w12, r6, m6⟩ := d2_run p5
  have lr6 := lr5.keep (r6.mono (by decide))
  have M5 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (slotA (1 + htChainOff 3), slotA 133), (0x4000, 0x41a0), (0x6000, 0x6328), (F - 304, F)] s t6 := fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m6, m5 a (by rng; omega), m4, m1]
  obtain ⟨t7, k, hk, s7, p7, P⟩ := path_run img (H := 0x50000) (gp := gd.pos) hF hl4 (by decide) (by decide) (by decide) p6 lr6.x2 w10 (w11.trans lr5.x25) (w12.trans lr5.x23)
    (hw.pt.frame M5 (by omega) (by rng; omega)) (E5.same m6).top.pair
  rw [v1'', ret_hsP (by decide)] at p7
  have m7 := P.mem
  rw [e37] at m7
  have M7 := m7
  have M : MemEqOutside (topR gd.pos F) s t7 := fun a ha => by
    unfold topR at ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [M7 a (by rng; omega), M5 a (by rng; omega)]
  have M' := M
  unfold topR at M'
  have R : RegsPreserved allClob s t7 := (((r1.trans r4 (c := allClob) (by decide) (by decide)).trans r5 (c := allClob) (fun _ h => h) (by decide)).trans r6
    (c := allClob) (fun _ h => h) (by decide)).trans P.regs (c := allClob) (fun _ h => h) (by decide)
  refine sdone (s6.trans s7) ⟨p7, ⟨?_, ?_, ?_, fun c hc => ?_, fun j hj => ?_⟩, R, M,
    cost_mono (cost_add (cost_st _ _) (cost_add k5 (cost_st _ _))) (by omega) (by omega)⟩ (by omega)
  · rw [← hw.got.ctr, ctr_addr]; exact fr M' (by decide) (by rng; omega)
  · rw [NonceAt, non_addr, P.non, authPath]
  · exact w2_frame hl4 M' hw.rem (by rng; omega)
  · have e : slotA (1 + htChainOff 3 + c) = slotA (1 + htChainOff 3) + 32 * c := by unfold slotA; ring
    exact node_frame M7 (node_frame (rs := []) (fun a _ => m6 a) (hch c hc) (by omega) (by simp)) (by omega) (by rng; omega)
  · rw [authPath]; exact P.path j hj

section Hyb

open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe

theorem d0_run_cold {s : MachineState} (hpc : s.pc = hsP 231) : ∃ t, ColdSteps s 2 2 t ∧ t.pc = hsP 235 ∧
    t.getReg .x20 = BitVec.ofNat 64 3 ∧ RegsPreserved [.x20] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, hs_steps_cold 231 2 d0 (by decide) s hpc (by simp [Result.obligsSafe, d0.res, Oblig.allSafe]), rfl, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem d1_run_cold {s : MachineState} (hpc : s.pc = hsP 235) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * 3)) (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * 3)) 3) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = SG_PC_ht_open3 ∧ t.getReg .x1 = hsP 238 ∧ t.getReg .x10 = s.getReg .x22 ∧ t.getReg .x11 = BitVec.ofNat 64 (slotA (1 + htChainOff 3)) ∧
      RegsPreserved [.x1, .x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have m3 := mv.chn
  simp only [bv_ofNat_add] at m3
  refine ⟨_, hs_steps_cold 235 3 d1 (by decide) s hpc ?_, by simp only [Result.toState_pc, d1.res, E.eval], rfl, rfl, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, CmpOp.eval,
      bv_ofNat_add, BitVec.add_zero, and_true, d1.res, h27]
    exact accN0_safe_hi (by omega) (by unfold VM_HI; omega) (by omega)
  · ev [d1.res, h27, m3]

theorem d2_run_cold {s : MachineState} (hpc : s.pc = hsP 238) : ∃ t, ColdSteps s 4 4 t ∧ t.pc = SG_PC_hs_path ∧ t.getReg .x1 = hsP 242 ∧ t.getReg .x10 = BitVec.ofNat 64 3 ∧
    t.getReg .x11 = s.getReg .x25 ∧ t.getReg .x12 = s.getReg .x23 ∧ RegsPreserved [.x1, .x10, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, hs_steps_cold 238 4 d2 (by decide) s hpc (by simp [Result.obligsSafe, d2.res, Oblig.allSafe]), by simp only [Result.toState_pc, d2.res, E.eval], rfl, rfl, rfl, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

def UntilPackSpecTop (opS opK : Nat) : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) (F : Nat) (ds : List Nat),
    Fr F → VM_HI + 160 ≤ F → SparseCacheAt s t3 → s.pc = hsP 231 → Env s seed t3 gd →
    LR s F 3 4 (topH 3) gd.pos → Ready s t3 gd.pos F ds →
    TopRun s (signTopM seed t3 gd.pos ds) (opS + 2919) (fun t o c => t.pc = hsP 242 ∧ LayerInMem t gd.pos 3 o ∧
      RegsPreserved allClob s t ∧ MemEqOutside (topR gd.pos F) s t ∧ Cost c (opK + 2919) 154)

theorem untilPack_top {opS opK : Nat} (img : CodeAt signImage SG_PC_hs_path pathCode) (hopens : SparseOpenSpecHyb opS opK) :
    UntilPackSpecTop opS opK := by
  intro s seed t3 gd F ds hF hFlo cache hpc henv hr hw
  have hl4 : 3 < 4 := by decide
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hf8 := hF.f8
  obtain ⟨o1, o2, o3⟩ := off_nums hl4
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := rgn gd.pos hl4
  have e37 : pEnd gd.pos 3 = 37 := (pos_nums gd.pos hl4).2.2.2.2.2.2.2.2.1 rfl
  have hlfN := (pos_nums gd.pos hl4).1
  have eF : (BitVec.ofNat 64 F).toNat = F := bv_ofNat_toNat_of_lt (by omega)
  obtain ⟨t1, s1, p1, v20, r1, m1⟩ := d0_run_cold hpc
  have E1 := henv.same m1
  have M1 : MemEqOutside [] s t1 := fun a _ => m1 a
  have lr1 : LR t1 F 3 3 (topH 3) gd.pos := ⟨(r1 _ (by decide)).trans hr.x2, v20, (r1 _ (by decide)).trans hr.x21, (r1 _ (by decide)).trans hr.x22, (r1 _ (by decide)).trans hr.x23,
    (r1 _ (by decide)).trans hr.x25, (r1 _ (by decide)).trans hr.x27⟩
  obtain ⟨t4, s4, p4, v1', v10, v11, r4, m4⟩ := d1_run_cold p1 lr1.x27 (E1.mt hl4)
  have M4 : MemEqOutside [] t1 t4 := fun a _ => m4 a
  have lr4 := lr1.keep (r4.mono (by decide))
  have x2 : (t4.getReg .x2).toNat = F := by rw [lr4.x2, eF]
  have hspSafe : StackSignSafe t4 160 :=
    ⟨⟨⟨by rw [x2]; exact hf8, by rw [x2]; unfold MS_TAB_END; omega, by rw [x2]; unfold MEMORY_BYTES; omega⟩,
      by rw [x2]; unfold VM_HI at hFlo; omega⟩,
     by rw [x2]; exact hFlo⟩
  have hop := hopens t4 t3 (gd.pos.leafAt 3) ds p4 hlfN
    (cache.frame fun a _ => (m4 a).trans (m1 a)) hw.got.lt
    (wdigs_frame M4 (wdigs_frame M1 hw.got.wd (by decide) (by simp)) (by decide) (by simp))
    hspSafe (v10.trans lr1.x22) v11
  have hmid : TopRun t4 (signTopM seed t3 gd.pos ds) (opS + 2814)
      (fun t7 o c => t7.pc = hsP 242 ∧ LayerInMem t7 gd.pos 3 o ∧
        RegsPreserved allClob s t7 ∧ MemEqOutside (topR gd.pos F) s t7 ∧ Cost c (opK + 2814) 154) := by
    rw [signTopM]
    refine hop.bind_flat (m₂ := 2814) fun t5 ch c5 ⟨⟨p5, r5, m5⟩, hch, k5⟩ _ => ?_
    rw [v1', ret_hsP (by decide)] at p5
    simp only [stk, x2] at m5
    have E5 := (E1.same m4).frame m5 (by rng; unfold Free; simp only; omega)
    have lr5 := lr4.keep (r5.mono (by decide))
    obtain ⟨t6, s6, p6, v1'', w10, w11, w12, r6, m6⟩ := d2_run_cold p5
    have lr6 := lr5.keep (r6.mono (by decide))
    have M5 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (slotA (1 + htChainOff 3), slotA 133), (0x4000, 0x41a0), (0x6000, 0x6328), (F - 304, F)] s t6 := fun a ha => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [m6, m5 a (by rng; omega), m4, m1]
    obtain ⟨t7, k, hk, s7, p7, P⟩ := path_run_cold img (H := 0x50000) (gp := gd.pos) hF (by omega) hl4 (by decide) (by decide) (by decide) p6 lr6.x2 w10 (w11.trans lr5.x25) (w12.trans lr5.x23)
      (hw.pt.frame M5 (by omega) (by rng; omega)) (E5.same m6).top.pair
    rw [v1'', ret_hsP (by decide)] at p7
    have m7 := P.mem
    rw [e37] at m7
    have M7 := m7
    have M : MemEqOutside (topR gd.pos F) s t7 := fun a ha => by
      unfold topR at ha
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [M7 a (by rng; omega), M5 a (by rng; omega)]
    have M' := M
    unfold topR at M'
    have R : RegsPreserved allClob s t7 := (((r1.trans r4 (c := allClob) (by decide) (by decide)).trans r5 (c := allClob) (fun _ h => h) (by decide)).trans r6
      (c := allClob) (fun _ h => h) (by decide)).trans P.regs (c := allClob) (fun _ h => h) (by decide)
    refine (TopRun.of_cold_steps_val (s6.trans s7) _).conseq (m₂ := 2814) (by omega) ?_
    rintro _ _ c2 ⟨rfl, rfl, _, hc2c, hc2b, _⟩ _
    refine ⟨p7, ⟨?_, ?_, ?_, fun c hc => ?_, fun j hj => ?_⟩, R, M, ?_⟩
    · rw [← hw.got.ctr, ctr_addr]; exact fr M' (by decide) (by rng; omega)
    · rw [NonceAt, non_addr, P.non, authPath]
    · exact w2_frame hl4 M' hw.rem (by rng; omega)
    · have e : slotA (1 + htChainOff 3 + c) = slotA (1 + htChainOff 3) + 32 * c := by unfold slotA; ring
      exact node_frame M7 (node_frame (rs := []) (fun a _ => m6 a) (hch c hc) (by omega) (by simp)) (by omega) (by rng; omega)
    · rw [authPath]; exact P.path j hj
    · simp only [Cost, ExecCost.add, hc2b, Nat.add_zero] at k5 ⊢; exact ⟨by omega, k5.2⟩
  refine (TopRun.steps_then (s1.trans s4) hmid).conseq (by omega) ?_
  rintro t o c ⟨c0, c1, _, hc0c, hc0b, _, ⟨h1, h2, h3, h4, hc1⟩, _, rfl⟩ _
  refine ⟨h1, h2, h3, h4, ?_⟩
  simp only [Cost, ExecCost.add, hc0b, Nat.zero_add] at hc1 ⊢
  exact ⟨by omega, hc1.2⟩

end Hyb

end ShrincsGolfCandidate.S2769.Machine.HtS

end E1HtSignTop3

namespace ShrincsGolfCandidate.S2769.Machine.HtS.Deferred
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

open FtsOwn (Nd nd_iff av8 store3)
abbrev pc := 0x4c5c#64
abbrev W := BitVec.ofNat 64
def copyCode : List (BitVec 32) := [
  0x00053283#32, 0x00529293#32, 0x405582b3#32, 0x0002b303#32, 0x0082b383#32,
  0x0102be03#32, 0x00663023#32, 0x00763423#32, 0x01c63823#32, 0x00850513#32,
  0x00d585b3#32, 0x02060613#32, 0xfce618e3#32, 0x00008067#32]

shrincs_block one := symRun {} (copyCode.take 13) pc 60
shrincs_block back := symRun {} (copyCode.drop 13) (pc + 52#64) 60

variable {s : MachineState} {l i : Nat} {xs : Active} {ds : List Nat}
abbrev stop (l : Nat) := slotA (1 + htChainOff (l+1))
abbrev dst (l i : Nat) := slotA (1 + htChainOff l) + 32*i
abbrev src (l i : Nat) := activeBase l + 32*(i * htW l + (htW l - 1))
abbrev pick (l i : Nat) (xs : Active) (ds : List Nat) :=
  (xs.getD i []).getD (htW l - 1 - ds.getD i 0) 0

section
variable (img : CodeAt signImage pc copyCode)
include img

theorem one_run {a b d e w v : Nat} {x : Node}
    (hp : s.pc = pc) (x10 : s.getReg .x10 = W a) (x11 : s.getReg .x11 = W b)
    (x12 : s.getReg .x12 = W d) (x13 : s.getReg .x13 = W w) (x14 : s.getReg .x14 = W e)
    (ha : a % 8 = 0) (ha' : a+8 ≤ 2^24) (hb : b % 8 = 0) (hb' : b+24 ≤ 2^24)
    (hd : d % 8 = 0) (hd' : d+32 ≤ e) (he : e ≤ 2^24) (hv : 32*v ≤ b)
    (digit : s.getMem (W a) = W v) (node : Nd s (b - 32*v) x) :
    ∃ t, Steps signImage s 13 13 t ∧ t.pc = (if d+32 = e then pc+52#64 else pc) ∧
      t.getReg .x10 = W (a+8) ∧ t.getReg .x11 = W (b+w) ∧ t.getReg .x12 = W (d+32) ∧
      Nd t d x ∧ RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12,.x28] s t ∧ MemEqOutside [(d,d+24)] s t := by
  have eq : W b - (W v <<< 5) = W (b-32*v) := by
    rw [shlN (by decide) (by omega),bv_ofNat_sub (by omega) (by omega)]
    congr 1; omega
  have mem := store3 (s := s) (t := one.res.toState s) (a := d) (nd := x) (fun _ => rfl)
    (by omega) (by ev [x12,W,Nat.add_zero]) (by ev [x12,W]) (by ev [x12,W])
    (by ev [x10,x11,W,digit,sh5,eq,Nat.add_zero]; exact node.1)
    (by ev [x10,x11,W,digit,sh5,eq,Nat.add_zero]; exact node.2.1)
    (by ev [x10,x11,W,digit,sh5,eq,Nat.add_zero]; exact node.2.2)
  have code : CodeAt signImage pc (copyCode.take 13) := CodeAt.sub img 0 13 (by decide)
  refine ⟨_,symRun_sound one code s hp ?_,?_,?_,?_,?_,mem.1,SymState.regsPreserved rfl _ _,mem.2⟩
  · ev [one.res,x10,x11,x12,W,digit,sh5,eq,Nat.add_zero]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> exact av8 (by omega) (by omega)
  · ev [one.res,x12,x14,W,bne_iff_ne]
    by_cases h : d+32 = e
    · rw [if_pos h, if_neg (by rw [h]; simp)]
    · rw [if_neg h, if_pos (ofNat_ne (by omega) (by omega) h)]
  all_goals ev [one.res,x10,x11,x12,x13,W]

omit img in
theorem layout (hl : l < 3) (hi : i < htL l) :
    0x620000 ≤ src l i ∧ src l i + 24 ≤ 0x640000 ∧ src l i % 8 = 0 ∧
    dst l i % 8 = 0 ∧ 0x2000 ≤ dst l i ∧ dst l i + 32 ≤ stop l ∧ stop l ≤ 0x30a0 ∧
    (dst l i + 32 = stop l ↔ i+1 = htL l) ∧ src l (i+1) = src l i + 32*htW l ∧
    dst l (i+1) = dst l i + 32 ∧ htL l ≤ 22 ∧ htW l ≤ 54 := by
  interval_cases l <;> norm_num [src,activeBase,activeOff,dst,stop,slotA,htChainOff,htL,htW] at * <;> omega

/-- Digits are read from the F result or a winning parent record. -/
structure Digits (s : MachineState) (a l : Nat) (ds : List Nat) : Prop where
  al : a % 8 = 0
  loc : a = 0x1260 ∨ 0x800000 ≤ a ∧ a+176 ≤ 0xde0000
  mem : ∀ j < htL l, ds.getD j 0 < htW l ∧ s.getMem (W (a+8*j)) = W (ds.getD j 0)

omit img in
theorem fromWin {i key : Nat} {w : Selected} (hl : l < 3) (hi : i ≤ REJ_CAP)
    (win : Retry.WinAt s l i key w) : Digits s (Retry.recordAt l i + 8) (l+1) w.word := by
  have ri : Retry.recordAt l i = 0x800000 + 0x21000*i + 0x20000 + 256*l := rfl
  unfold REJ_CAP at hi
  refine ⟨by omega, Or.inr ⟨by omega, by omega⟩, fun j hj => ?_⟩
  rw [show Retry.recordAt l i + 8 + 8*j = Retry.recordAt l i + 8*(1+j) by omega]
  exact win.digit j hj

omit img in
theorem fromF (wd : WDigs s ds (htL 0)) (lt : ∀ j, ds.getD j 0 < htW 0) :
    Digits s 0x1260 0 ds := by
  refine ⟨by decide, Or.inl rfl, fun j hj => ⟨lt j, ?_⟩⟩
  rw [W,BitVec.ofNat_add]
  exact wd j hj

theorem loop {a : Nat} (hl : l < 3) (n : Nat) (len : i+n+1 = htL l)
    (hp : s.pc = pc) (x10 : s.getReg .x10 = W (a+8*i)) (x11 : s.getReg .x11 = W (src l i))
    (x12 : s.getReg .x12 = W (dst l i)) (x13 : s.getReg .x13 = W (32*htW l))
    (x14 : s.getReg .x14 = W (stop l)) (digits : Digits s a l ds) (active : ActiveAt s l xs) :
    ∃ t, Steps signImage s (13*(n+1)) (13*(n+1)) t ∧ t.pc = pc+52#64 ∧
      RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12,.x28] s t ∧ MemEqOutside [(dst l i,stop l)] s t ∧
      ∀ j, i ≤ j → j < htL l → Nd t (dst l j) (pick l j xs ds) := by
  induction n generalizing i s
  all_goals
    have hi : i < htL l := by omega
    obtain ⟨lo,up,al,da,dl,du,de,done,next,nd,L,Wb⟩ := layout hl hi
    have loc := digits.loc
    have aa := digits.al
    obtain ⟨hv,rd⟩ := digits.mem i hi
    have eq : src l i - 32 * ds.getD i 0 = activeBase l + 32*(i * htW l + (htW l - 1 - ds.getD i 0)) := by
      unfold src; omega
    have node : Nd s (src l i - 32 * ds.getD i 0) (pick l i xs ds) := by
      rw [eq]; exact nd_iff.mp (active.mem i hi _ (by omega))
    obtain ⟨u,st,pu,u10,u11,u12,put,r,m⟩ := one_run img hp x10 x11 x12 x13 x14
      (by omega) (by omega) al (by omega) da du (by omega) (by omega) rd node
    have rc : RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12,.x28] s u := r
    rw [if_congr done rfl rfl] at pu
  case zero =>
    rw [if_pos (by omega)] at pu
    exact ⟨u,st,pu,rc,m.mono (fun b hb => by rngat hb; omega),fun j h1 h2 => by
      obtain rfl : j = i := by omega
      exact put⟩
  case succ n ih =>
    rw [if_neg (by omega)] at pu
    have ac := TreeT.Live.preserve hl active (fun b b1 b2 => m b (by
      have := (TreeT.Live.bounds hl).1
      rng; omega))
    have di : Digits u a l ds := by
      refine ⟨aa,loc, fun j hj => ⟨(digits.mem j hj).1, ?_⟩⟩
      rw [FtsOwn.mem_nat m (by omega) (by rng; omega)]
      exact (digits.mem j hj).2
    obtain ⟨v,z,pv,rv,mv,out⟩ := ih (i := i+1) (by omega) pu
      (by rw [u10]; congr 1) (by rw [next,u11]) (by rw [nd,u12])
      ((r _ (by decide)).trans x13) ((r _ (by decide)).trans x14) di ac
    rw [nd] at mv
    refine ⟨v,(st.trans z).of_eq (by omega) (by omega),pv,
      rc.trans rv (fun _ h => h) (fun _ h => h),fun b hb => ?_,fun j h1 h2 => ?_⟩
    · rngat hb
      rw [mv b (by rng; omega),m b (by rng; omega)]
    · rcases Nat.eq_or_lt_of_le h1 with rfl | h
      · exact put.frame mv (by omega) (by rng; omega)
      · exact out j h h2


theorem open_run {a : Nat} (hl : l < 3) (hp : s.pc = pc)
    (x10 : s.getReg .x10 = W a) (x11 : s.getReg .x11 = W (src l 0))
    (x12 : s.getReg .x12 = W (dst l 0)) (x13 : s.getReg .x13 = W (32*htW l))
    (x14 : s.getReg .x14 = W (stop l)) (digits : Digits s a l ds) (active : ActiveAt s l xs)
    (p : HTPos) (win : Selected) :
    ∃ t k, k ≤ 287 ∧ Steps signImage s k k t ∧ Ret s t callerClob [(dst l 0,stop l)] ∧
      ∀ j < htL l, NodeAt t (W (slotA (1 + htChainOff l + j)))
        ((openLayer p l win xs ds).chains.getD j 0) := by
  have b : 0 < htL l ∧ htL l ≤ 22 := by interval_cases l <;> decide
  obtain ⟨u,st,pu,r,m,out⟩ := loop img hl (htL l - 1) (i := 0) (a := a)
    (by omega) hp x10 x11 x12 x13 x14 digits active
  have code : CodeAt signImage (pc + 52#64) (copyCode.drop 13) := CodeAt.sub img 13 1 (by decide)
  have last : Steps signImage u 1 1 (back.res.toState u) := symRun_sound back code u pu trivial
  have rr : RegsPreserved [] u (back.res.toState u) := SymState.regsPreserved rfl _ _
  refine ⟨_,_,by omega, st.trans last, ⟨?_,r.trans rr (by decide) (by decide),m⟩, fun j hj => ?_⟩
  · rw [← r .x1 (by decide)]; rfl
  · simp only [openLayer,List.getD_eq_getElem _ _ (by simpa using hj :
        ((List.range (htL l)).map fun i => pick l i xs ds).length > j),List.getElem_map,List.getElem_range]
    rw [show slotA (1 + htChainOff l + j) = dst l j by unfold dst slotA; omega]
    exact nd_iff.mpr (out j (Nat.zero_le _) hj)
end

def layerCode : List (BitVec 32) := [
  0x6e0010ef#32, 0x000012b7#32, 0x003a1313#32, 0x006282b3#32, 0x0602b823#32,
  0x000a0513#32, 0x000c8593#32, 0x000b8613#32, 0x05c000ef#32]
abbrev LayerImage := CodeAt signImage (hsP 214) layerCode
shrincs_block first := symRun {} (layerCode.take 1) (hsP 214) 60
shrincs_block second := symRun {} ((layerCode.drop 1).take 8) (hsP 215) 60

section
variable (img : LayerImage)
include img

theorem dispatch {s : MachineState} {F l H : Nat} {p : HTPos} (hl : l < 3)
    (hp : s.pc = hsP 215) (lr : LR s F l l H p) :
    ∃ t, Steps signImage s 8 8 t ∧ t.pc = SG_PC_hs_path ∧ t.getReg .x1 = hsP 223 ∧
      t.getReg .x10 = W l ∧ t.getReg .x11 = W H ∧ t.getReg .x12 = W (lfN l (p.leafAt l)) ∧
      t.getMem (W (0x1070+8*l)) = 0#64 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1070+8*l,0x1070+8*l+8)] s t := by
  have x20 := lr.x20
  have e3 := shlN (a := l) (k := 3) (by decide) (by omega)
  have e : l * 2^3 + 4208 = 0x1070+8*l := by omega
  have e' : l * 2^3 + 4096 + 112 = 0x1070+8*l := by omega
  refine ⟨_,symRun_sound second (CodeAt.sub img 1 8 (by decide)) s hp ?_,rfl,rfl,x20,lr.x25,lr.x23,?_,
    SymState.regsPreserved rfl _ _,memOne (by omega) fun a ha => ?_⟩
  all_goals ev [second.res,x20,sh3,e3,e,e']
  · exact accN0 (by omega) (by omega)
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega))]

def layerR (p : HTPos) (l F : Nat) : List (Nat × Nat) :=
  [(dst l 0,stop l),(0x1070+8*l,0x1070+8*l+8),(0x1a20+8*l,0x1a20+8*l+8),
   (mnodeA (laySlot p l),mnodeA (pEnd p l)),(F+160,F+168)]

/-- Complete one lower opening from the retained heap and active chains.
The counter is reset also on a cache hit. -/
theorem layer_run (copy : CodeAt signImage pc copyCode) (path : CodeAt signImage SG_PC_hs_path pathCode)
    {s : MachineState} {p : HTPos} {l F H a : Nat} {xs : Active} {ds : List Nat} {win : Selected}
    (hF : Fr F) (hl : l < 3) (hH8 : H % 8 = 0) (hHlo : 0x50000 ≤ H) (hH : H ≤ 0xde0000)
    (hp : s.pc = hsP 214) (lr : LR s F l l H p) (pt : PT s F (laySlot p l))
    (x10 : s.getReg .x10 = W a) (x11 : s.getReg .x11 = W (src l 0))
    (x12 : s.getReg .x12 = W (dst l 0)) (x13 : s.getReg .x13 = W (32*htW l))
    (x14 : s.getReg .x14 = W (stop l)) (digits : Digits s a l ds) (active : ActiveAt s l xs)
    (pair : PairAt s (W H) (htShape l) win.pair)
    (carry : W2At s (ADDR_CARRY + W (16*(l+1))) (auth0Strip l (sibling p l win.pair)).1) :
    ∃ t k, k ≤ 426 ∧ Steps signImage s k k t ∧ t.pc = hsP 223 ∧
      RegsPreserved callerClob s t ∧ MemEqOutside (layerR p l F) s t ∧
      LayerInMem t p l (openLayer p l win xs ds) ∧ PT t F (laySlot p (l+1)) := by
  have hl4 : l < 4 := by omega
  obtain ⟨lo,hi,top⟩ := hF.num
  obtain ⟨o1,o2,o3⟩ := off_nums hl4
  obtain ⟨q1,q2,q3,q4,q5,q6,q7,q8,q9,q10⟩ := rgn p hl4
  have a0 : dst l 0 = slotA (1+htChainOff l) := by simp [dst]
  have z0 : stop l = slotA (1+htChainOff (l+1)) := rfl
  have s1 := symRun_sound first (CodeAt.sub img 0 1 (by decide)) s hp trivial
  have p1 : (first.res.toState s).pc = pc := rfl
  have x1 : (first.res.toState s).getReg .x1 = hsP 215 := rfl
  have r1 : RegsPreserved [.x1] s (first.res.toState s) := SymState.regsPreserved rfl _ _
  have m1 : ∀ b, (first.res.toState s).getMem b = s.getMem b := fun _ => rfl
  have run := open_run copy (ds := ds) (xs := xs) hl p1 x10 x11 x12 x13 x14
    ⟨digits.al,digits.loc,digits.mem⟩ ⟨active.len,active.size,active.mem⟩ p win
  generalize first.res.toState s = u at *
  obtain ⟨v,k,hk,s2,⟨p2,r2,m2⟩,chains⟩ := run
  rw [x1,ret_hsP (by decide)] at p2
  have R : RegsPreserved callerClob s v := r1.trans r2 (by decide) (fun _ h => h)
  obtain ⟨w,s3,p3,v1,v10,v11,v12,ctr,r3,m3⟩ := dispatch img hl p2 (lr.keep (R.mono (by decide)))
  have M : MemEqOutside [(dst l 0,stop l),(0x1070+8*l,0x1070+8*l+8)] s w := fun b hb => by
    rngat hb
    rw [m3 b (by rng; omega),m2 b (by rng; omega),m1]
  have R3 : RegsPreserved callerClob s w := R.trans r3 (fun _ h => h) (fun _ h => h)
  have bound : 64 * 2 ^ htHeight l ≤ 0x10000 := by interval_cases l <;> decide
  obtain ⟨t,n,hn,s4,p4,P⟩ := path_run path hF hl4 hH8 hHlo hH p3 ((R3 _ (by decide)).trans lr.x2)
    v10 v11 v12 (pt.frame M (by omega) (by rng; omega)) (pair_frame hl4 (by omega) pair M (by rng; omega))
  rw [v1,ret_hsP (by decide)] at p4
  have s1' : Steps signImage s 1 1 u := s1
  have m4 := P.mem
  have mt : MemEqOutside (layerR p l F) s t := fun b hb => by
    unfold layerR at hb
    rngat hb
    rw [m4 b (by rng; omega),M b (by rng; omega)]
  refine ⟨_,_,by omega,((s1'.trans s2).trans s3).trans s4,p4,
    R3.trans P.regs (fun _ h => h) (by decide),mt,⟨?_,?_,?_,fun i hi => ?_,P.path⟩,?_⟩
  · rw [ctr_addr,fr m4 (by omega) (by rng; omega)]
    exact ctr
  · rw [NonceAt,non_addr]; exact P.non
  · exact w2_frame hl4 mt carry (by unfold layerR; rng; omega)
  · have eq : slotA (1+htChainOff l+i) = slotA (1+htChainOff l)+32*i := by unfold slotA; ring
    exact node_frame m4 (node_frame m3 (chains i hi) (by omega) (by rng; omega)) (by omega) (by rng; omega)
  · rw [(pos_nums p hl4).2.2.2.2.2.2.2.1 hl]
    exact P.pt
end

section Cold

open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe FtsOwn

section
variable (img : CodeAt signImage pc copyCode)
include img

theorem one_run_cold {a b d e w v : Nat} {x : Node}
    (hp : s.pc = pc) (x10 : s.getReg .x10 = W a) (x11 : s.getReg .x11 = W b)
    (x12 : s.getReg .x12 = W d) (x13 : s.getReg .x13 = W w) (x14 : s.getReg .x14 = W e)
    (ha : a % 8 = 0) (ha' : a+8 ≤ 0xfd0000) (hb : b % 8 = 0) (hb' : b+24 ≤ 0xfd0000)
    (hd : d % 8 = 0) (hd' : d+32 ≤ e) (he : e ≤ 0xfd0000) (hv : 32*v ≤ b)
    (digit : s.getMem (W a) = W v) (node : Nd s (b - 32*v) x) :
    ∃ t, ColdSteps s 13 13 t ∧ t.pc = (if d+32 = e then pc+52#64 else pc) ∧
      t.getReg .x10 = W (a+8) ∧ t.getReg .x11 = W (b+w) ∧ t.getReg .x12 = W (d+32) ∧
      Nd t d x ∧ RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12,.x28] s t ∧ MemEqOutside [(d,d+24)] s t := by
  have eq : W b - (W v <<< 5) = W (b-32*v) := by
    rw [shlN (by decide) (by omega),bv_ofNat_sub (by omega) (by omega)]
    congr 1; omega
  have mem := store3 (s := s) (t := one.res.toState s) (a := d) (nd := x) (fun _ => rfl)
    (by omega) (by ev [x12,W,Nat.add_zero]) (by ev [x12,W]) (by ev [x12,W])
    (by ev [x10,x11,W,digit,sh5,eq,Nat.add_zero]; exact node.1)
    (by ev [x10,x11,W,digit,sh5,eq,Nat.add_zero]; exact node.2.1)
    (by ev [x10,x11,W,digit,sh5,eq,Nat.add_zero]; exact node.2.2)
  have code : CodeAt signImage pc (copyCode.take 13) := CodeAt.sub img 0 13 (by decide)
  refine ⟨_,symRun_cold_sound one code s hp ?_ (by decide) (by decide),?_,?_,?_,?_,mem.1,SymState.regsPreserved rfl _ _,mem.2⟩
  · evS [one.res,x10,x11,x12,W,digit,sh5,eq,bv_ofNat_add,Nat.add_zero]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> exact sav8Lo (by omega) (by omega)
  · ev [one.res,x12,x14,W,bne_iff_ne]
    by_cases h : d+32 = e
    · rw [if_pos h, if_neg (by rw [h]; simp)]
    · rw [if_neg h, if_pos (ofNat_ne (by omega) (by omega) h)]
  all_goals ev [one.res,x10,x11,x12,x13,W]

theorem loop_cold {a : Nat} (hl : l < 3) (n : Nat) (len : i+n+1 = htL l)
    (hp : s.pc = pc) (x10 : s.getReg .x10 = W (a+8*i)) (x11 : s.getReg .x11 = W (src l i))
    (x12 : s.getReg .x12 = W (dst l i)) (x13 : s.getReg .x13 = W (32*htW l))
    (x14 : s.getReg .x14 = W (stop l)) (digits : Digits s a l ds) (active : ActiveAt s l xs) :
    ∃ t, ColdSteps s (13*(n+1)) (13*(n+1)) t ∧ t.pc = pc+52#64 ∧
      RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12,.x28] s t ∧ MemEqOutside [(dst l i,stop l)] s t ∧
      ∀ j, i ≤ j → j < htL l → Nd t (dst l j) (pick l j xs ds) := by
  induction n generalizing i s
  all_goals
    have hi : i < htL l := by omega
    obtain ⟨lo,up,al,da,dl,du,de,done,next,nd,L,Wb⟩ := layout hl hi
    have loc := digits.loc
    have aa := digits.al
    obtain ⟨hv,rd⟩ := digits.mem i hi
    have eq : src l i - 32 * ds.getD i 0 = activeBase l + 32*(i * htW l + (htW l - 1 - ds.getD i 0)) := by
      unfold src; omega
    have node : Nd s (src l i - 32 * ds.getD i 0) (pick l i xs ds) := by
      rw [eq]; exact nd_iff.mp (active.mem i hi _ (by omega))
    obtain ⟨u,st,pu,u10,u11,u12,put,r,m⟩ := one_run_cold img hp x10 x11 x12 x13 x14
      (by omega) (by omega) al (by omega) da du (by omega) (by omega) rd node
    have rc : RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12,.x28] s u := r
    rw [if_congr done rfl rfl] at pu
  case zero =>
    rw [if_pos (by omega)] at pu
    exact ⟨u,st,pu,rc,m.mono (fun b hb => by rngat hb; omega),fun j h1 h2 => by
      obtain rfl : j = i := by omega
      exact put⟩
  case succ n ih =>
    rw [if_neg (by omega)] at pu
    have ac := TreeT.Live.preserve hl active (fun b b1 b2 => m b (by
      have := (TreeT.Live.bounds hl).1
      rng; omega))
    have di : Digits u a l ds := by
      refine ⟨aa,loc, fun j hj => ⟨(digits.mem j hj).1, ?_⟩⟩
      rw [FtsOwn.mem_nat m (by omega) (by rng; omega)]
      exact (digits.mem j hj).2
    obtain ⟨v,z,pv,rv,mv,out⟩ := ih (i := i+1) (by omega) pu
      (by rw [u10]; congr 1) (by rw [next,u11]) (by rw [nd,u12])
      ((r _ (by decide)).trans x13) ((r _ (by decide)).trans x14) di ac
    rw [nd] at mv
    refine ⟨v,(st.trans z).of_eq (by omega) (by omega),pv,
      rc.trans rv (fun _ h => h) (fun _ h => h),fun b hb => ?_,fun j h1 h2 => ?_⟩
    · rngat hb
      rw [mv b (by rng; omega),m b (by rng; omega)]
    · rcases Nat.eq_or_lt_of_le h1 with rfl | h
      · exact put.frame mv (by omega) (by rng; omega)
      · exact out j h h2

theorem open_run_cold {a : Nat} (hl : l < 3) (hp : s.pc = pc)
    (x10 : s.getReg .x10 = W a) (x11 : s.getReg .x11 = W (src l 0))
    (x12 : s.getReg .x12 = W (dst l 0)) (x13 : s.getReg .x13 = W (32*htW l))
    (x14 : s.getReg .x14 = W (stop l)) (digits : Digits s a l ds) (active : ActiveAt s l xs)
    (p : HTPos) (win : Selected) :
    ∃ t k, k ≤ 287 ∧ ColdSteps s k k t ∧ Ret s t callerClob [(dst l 0,stop l)] ∧
      ∀ j < htL l, NodeAt t (W (slotA (1 + htChainOff l + j)))
        ((openLayer p l win xs ds).chains.getD j 0) := by
  have b : 0 < htL l ∧ htL l ≤ 22 := by interval_cases l <;> decide
  obtain ⟨u,st,pu,r,m,out⟩ := loop_cold img hl (htL l - 1) (i := 0) (a := a)
    (by omega) hp x10 x11 x12 x13 x14 digits active
  have code : CodeAt signImage (pc + 52#64) (copyCode.drop 13) := CodeAt.sub img 13 1 (by decide)
  have last : ColdSteps u 1 1 (back.res.toState u) := symRun_cold_sound back code u pu trivial (by decide) (by decide)
  have rr : RegsPreserved [] u (back.res.toState u) := SymState.regsPreserved rfl _ _
  refine ⟨_,_,by omega, st.trans last, ⟨?_,r.trans rr (by decide) (by decide),m⟩, fun j hj => ?_⟩
  · rw [← r .x1 (by decide)]; rfl
  · simp only [openLayer,List.getD_eq_getElem _ _ (by simpa using hj :
        ((List.range (htL l)).map fun i => pick l i xs ds).length > j),List.getElem_map,List.getElem_range]
    rw [show slotA (1 + htChainOff l + j) = dst l j by unfold dst slotA; omega]
    exact nd_iff.mpr (out j (Nat.zero_le _) hj)
end

section
variable (img : LayerImage)
include img

theorem dispatch_cold {s : MachineState} {F l H : Nat} {p : HTPos} (hl : l < 3)
    (hp : s.pc = hsP 215) (lr : LR s F l l H p) :
    ∃ t, ColdSteps s 8 8 t ∧ t.pc = SG_PC_hs_path ∧ t.getReg .x1 = hsP 223 ∧
      t.getReg .x10 = W l ∧ t.getReg .x11 = W H ∧ t.getReg .x12 = W (lfN l (p.leafAt l)) ∧
      t.getMem (W (0x1070+8*l)) = 0#64 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1070+8*l,0x1070+8*l+8)] s t := by
  have x20 := lr.x20
  have e3 := shlN (a := l) (k := 3) (by decide) (by omega)
  have e : l * 2^3 + 4208 = 0x1070+8*l := by omega
  have e' : l * 2^3 + 4096 + 112 = 0x1070+8*l := by omega
  refine ⟨_,symRun_cold_sound second (CodeAt.sub img 1 8 (by decide)) s hp ?_ (by decide) (by decide),rfl,rfl,x20,lr.x25,lr.x23,?_,
    SymState.regsPreserved rfl _ _,memOne (by omega) fun a ha => ?_⟩
  · simp only [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, CmpOp.eval,
      bv_ofNat_add, BitVec.add_zero, and_true, second.res, x20, sh3, e3, e, e']
    exact accN0_safe_lo (by omega) (by unfold VM_LO; omega)
  all_goals ev [second.res,x20,sh3,e3,e,e']
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega))]

theorem layer_run_cold (copy : CodeAt signImage pc copyCode) (path : CodeAt signImage SG_PC_hs_path pathCode)
    {s : MachineState} {p : HTPos} {l F H a : Nat} {xs : Active} {ds : List Nat} {win : Selected}
    (hF : Fr F) (hFlo : VM_HI ≤ F) (hl : l < 3) (hH8 : H % 8 = 0) (hHlo : 0x50000 ≤ H) (hH : H ≤ 0xde0000)
    (hp : s.pc = hsP 214) (lr : LR s F l l H p) (pt : PT s F (laySlot p l))
    (x10 : s.getReg .x10 = W a) (x11 : s.getReg .x11 = W (src l 0))
    (x12 : s.getReg .x12 = W (dst l 0)) (x13 : s.getReg .x13 = W (32*htW l))
    (x14 : s.getReg .x14 = W (stop l)) (digits : Digits s a l ds) (active : ActiveAt s l xs)
    (pair : PairAt s (W H) (htShape l) win.pair)
    (carry : W2At s (ADDR_CARRY + W (16*(l+1))) (auth0Strip l (sibling p l win.pair)).1) :
    ∃ t k, k ≤ 426 ∧ ColdSteps s k k t ∧ t.pc = hsP 223 ∧
      RegsPreserved callerClob s t ∧ MemEqOutside (layerR p l F) s t ∧
      LayerInMem t p l (openLayer p l win xs ds) ∧ PT t F (laySlot p (l+1)) := by
  have hl4 : l < 4 := by omega
  obtain ⟨lo,hi,top⟩ := hF.num
  obtain ⟨o1,o2,o3⟩ := off_nums hl4
  obtain ⟨q1,q2,q3,q4,q5,q6,q7,q8,q9,q10⟩ := rgn p hl4
  have a0 : dst l 0 = slotA (1+htChainOff l) := by simp [dst]
  have z0 : stop l = slotA (1+htChainOff (l+1)) := rfl
  have s1 := symRun_cold_sound first (CodeAt.sub img 0 1 (by decide)) s hp trivial (by decide) (by decide)
  have p1 : (first.res.toState s).pc = pc := rfl
  have x1 : (first.res.toState s).getReg .x1 = hsP 215 := rfl
  have r1 : RegsPreserved [.x1] s (first.res.toState s) := SymState.regsPreserved rfl _ _
  have m1 : ∀ b, (first.res.toState s).getMem b = s.getMem b := fun _ => rfl
  have run := open_run_cold copy (ds := ds) (xs := xs) hl p1 x10 x11 x12 x13 x14
    ⟨digits.al,digits.loc,digits.mem⟩ ⟨active.len,active.size,active.mem⟩ p win
  generalize first.res.toState s = u at *
  obtain ⟨v,k,hk,s2,⟨p2,r2,m2⟩,chains⟩ := run
  rw [x1,ret_hsP (by decide)] at p2
  have R : RegsPreserved callerClob s v := r1.trans r2 (by decide) (fun _ h => h)
  obtain ⟨w,s3,p3,v1,v10,v11,v12,ctr,r3,m3⟩ := dispatch_cold img hl p2 (lr.keep (R.mono (by decide)))
  have M : MemEqOutside [(dst l 0,stop l),(0x1070+8*l,0x1070+8*l+8)] s w := fun b hb => by
    rngat hb
    rw [m3 b (by rng; omega),m2 b (by rng; omega),m1]
  have R3 : RegsPreserved callerClob s w := R.trans r3 (fun _ h => h) (fun _ h => h)
  have bound : 64 * 2 ^ htHeight l ≤ 0x10000 := by interval_cases l <;> decide
  obtain ⟨t,n,hn,s4,p4,P⟩ := path_run_cold path hF hFlo hl4 hH8 hHlo hH p3 ((R3 _ (by decide)).trans lr.x2)
    v10 v11 v12 (pt.frame M (by omega) (by rng; omega)) (pair_frame hl4 (by omega) pair M (by rng; omega))
  rw [v1,ret_hsP (by decide)] at p4
  have s1' : ColdSteps s 1 1 u := s1
  have m4 := P.mem
  have mt : MemEqOutside (layerR p l F) s t := fun b hb => by
    unfold layerR at hb
    rngat hb
    rw [m4 b (by rng; omega),M b (by rng; omega)]
  refine ⟨_,_,by omega,((s1'.trans s2).trans s3).trans s4,p4,
    R3.trans P.regs (fun _ h => h) (by decide),mt,⟨?_,?_,?_,fun i hi => ?_,P.path⟩,?_⟩
  · rw [ctr_addr,fr m4 (by omega) (by rng; omega)]
    exact ctr
  · rw [NonceAt,non_addr]; exact P.non
  · exact w2_frame hl4 mt carry (by unfold layerR; rng; omega)
  · have eq : slotA (1+htChainOff l+i) = slotA (1+htChainOff l)+32*i := by unfold slotA; ring
    exact node_frame m4 (node_frame m3 (chains i hi) (by omega) (by rng; omega)) (by omega) (by rng; omega)
  · rw [(pos_nums p hl4).2.2.2.2.2.2.2.1 hl]
    exact P.pt
end

end Cold
end ShrincsGolfCandidate.S2769.Machine.HtS.Deferred

namespace ShrincsGolfCandidate.S2769.Machine.HtS.Hit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

open ShrincsGolfCandidate.S2769.Bud

abbrev pc := 0x4c94#64
def hitCode : List (BitVec 32) := [
  0x00006737#32, 0xc0070713#32, 0xa54fd0ef#32, 0x000a0513#32, 0x000a8593#32,
  0x000b0613#32, 0x070db683#32, 0x018db703#32, 0x020db783#32, 0xfff78793#32,
  0x00006837#32, 0xc0080813#32, 0xcc4fd0ef#32]
abbrev HitImage := CodeAt signImage pc hitCode

shrincs_block b4 := symRun {} (hitCode.take 3) pc 60
shrincs_block b5 := symRun {} ((hitCode.drop 3).take 10) (pc + 12#64) 60

section
variable (img : HitImage)
include img
theorem b4_run {s : MachineState} (hpc : s.pc = pc) : ∃ t, Steps signImage s 3 3 t ∧ t.pc = SG_PC_hs_coefs ∧ t.getReg .x1 = pc + 12#64 ∧ t.getReg .x14 = coefBufA ∧
    RegsPreserved [.x1, .x14] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, symRun_sound b4 (CodeAt.sub img 0 3 (by decide)) s hpc (by simp [Result.obligs, b4.res, Oblig.all]), by simp only [Result.toState_pc, b4.res, E.eval], rfl, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem b5_run {s : MachineState} {l tree lf : Nat} (hpc : s.pc = pc + 12#64) (hl : l < 4) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l)) (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) :
    ∃ t, Steps signImage s 10 10 t ∧ t.pc = SG_PC_ht_leaf ∧ t.getReg .x1 = pc + 52#64 ∧ t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧
      t.getReg .x12 = BitVec.ofNat 64 lf ∧ t.getReg .x13 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) ∧ t.getReg .x14 = BitVec.ofNat 64 (htL l) ∧ t.getReg .x15 = BitVec.ofNat 64 (htW l - 1) ∧
      t.getReg .x16 = coefBufA ∧ RegsPreserved [.x1, .x10, .x11, .x12, .x13, .x14, .x15, .x16] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have m2 := mv.chn; have m3 := mv.L; have m4 := mv.w
  simp only [bv_ofNat_add] at m2 m3 m4
  obtain ⟨W, hW⟩ : ∃ W, htW l = W + 1 := ⟨htW l - 1, by have := nums hl; omega⟩
  have := nums hl
  refine ⟨_, symRun_sound b5 (CodeAt.sub img 3 10 (by decide)) s hpc ?_, by simp only [Result.toState_pc, b5.res, E.eval], rfl, rfl |>.trans h20, rfl |>.trans h21, h22, ?_, ?_, ?_, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · ev [b5.res, h27]; exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩
  · ev [b5.res, h27, m2]
  · ev [b5.res, h27, m3]
  · simp only [Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, b5.res, h27, bv_ofNat_add 16775792, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl]
    rw [bv_ofNat_add, m4, hW, ofNat_dec (by omega)]; rfl


def hitR (l F : Nat) : List (Nat × Nat) :=
  [(0x1000,0x1060),(0x1600,0x1780),(0x3600,0x38d0),(0x4000,0x41a0),(0x5c00,0x5f28),
    (0x70000,0x87400),(activeBase l,activeBase (l+1)),(F-160,F)]

/-- On a hit the previous selection is final. Only the active chains are regenerated. -/
theorem hit_run (active : ActiveLeafSpec) {s : MachineState} {seed : BitVec 128} {gd : GoodDigest}
    {t3 : Scheme.Top} {F l H : Nat} {cache : PrefixCache} {win : Selected} (up : Node)
    (hF : Fr F) (hl : l < 3) (hp : s.pc = pc)
    (env : Env s seed t3 gd) (lr : LR s F l l H gd.pos)
    (hit : cache.wins.lookup (l,htTree l gd.pos.nat) = some win) :
    SimRun signImage s (signTreeS (againU fullUP) seed gd.pos l up cache) 300022
      (fun t r c => t.pc = pc + 52#64 ∧ RegsPreserved callerClob s t ∧ MemEqOutside (hitR l F) s t ∧
        Cost c 300022 (13 + htL l * (htW l - 1)) ∧ ∃ xs, r = some (win,xs,cache) ∧ ActiveAt t l xs) := by
  obtain ⟨lo,hi,top⟩ := hF.num
  have align := hF.f8
  have hl4 : l < 4 := by omega
  have lf := (pos_nums gd.pos hl4).1
  have lf' := (staging_room.1 l hl4).1
  simp only [signTreeS,hit]
  obtain ⟨t1,s1,p1,v1,v14,r1,m1⟩ := b4_run img hp
  have cr := coef_run (ret := pc + 12#64) (by decide) hF hl4 (Or.inl rfl : CBuf coefBufA)
    (lr.keep (r1.mono (by decide))) (env.same m1) p1 v1 v14
  refine srun (m := 210009 + 90010) s1 (SimRun.bind_flat (m₂ := 90010) cr ?_) le_rfl
  rintro t2 cs c ⟨p2,r2,m2,co,c2⟩ _
  have mt := (env.same m1).frame m2 (by
    simp only [coR,show coefBufA.toNat = 0x5c00 from rfl]
    rng; unfold Free; simp only; omega)
  have R2 : RegsPreserved callerClob s t2 := r1.trans r2 (by decide) (fun _ h => h)
  have L := lr.keep (R2.mono (by decide))
  obtain ⟨t3',s3,p3,w1,w10,w11,w12,w13,w14,w15,w16,r3,m3⟩ :=
    b5_run img p2 hl4 L.x20 L.x21 L.x22 L.x27 (mt.mt hl4)
  have x2 : (t3'.getReg .x2).toNat = F := by rw [r3 _ (by decide), L.x2, bv_ofNat_toNat_of_lt (by omega)]
  have M3 : MemEqOutside [] t2 t3' := fun a _ => m3 a
  have co3 : CoefAt t3' coefBufA cs := ⟨co.pos,co.len,co.lt,fun i h =>
    node_frame M3 (co.mem i h) (by have := co.len; simp only [coefBufA,BitVec.toNat_add,BitVec.toNat_ofNat]; omega) (by simp),
    (m3 _).trans co.last⟩
  have run := (active t3' p3 l _ _ cs coefBufA hl lf (Or.inl rfl) co3
    (by unfold StackMS MS_TAB_END MEMORY_BYTES; rw [x2]; omega) w10 w11 w12 w13 w14 w15 w16).map
    (fun lv => some (win,lv.2,cache))
  rw [map_eq_bind_pure_comp] at run
  refine srun s3 (run.conseq le_rfl ?_) le_rfl
  rintro t _ d ⟨lv,⟨⟨p4,r4,m4⟩,_,_,act,c4⟩,rfl⟩ _
  rw [w1,show (pc + 52#64) &&& ~~~1#64 = pc + 52#64 from rfl] at p4
  refine ⟨p4,(R2.trans r3 (c := callerClob) (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (fun _ h => h),
    fun b hb => ?_,cost_pre (cost_add c2 (cost_pre c4)),lv.2,rfl,act⟩
  simp only [hitR,coR,stk,x2,show coefBufA.toNat = 0x5c00 from rfl] at hb m2 m4
  rngat hb
  rw [m4 b (by rng; omega),m3,m2 b (by rng; omega),m1]


end

def pick (p : HTPos) (l cr : Nat) (cache : PrefixCache) (r : TreeU) :
    Option (Selected × Active × PrefixCache) :=
  match r.top with
  | none => none
  | some (q,a) =>
    let w : Selected := ⟨q,(decodeHWotsTarget (l+1) cr a).getD []⟩
    some (w,r.active,{cache with wins := ((l,htTree l p.nat),w) :: cache.wins})

theorem miss_eq {p : HTPos} {l : Nat} {cache : PrefixCache}
    (seed : BitVec 128) (up : Node) (miss : cache.wins.lookup (l,htTree l p.nat) = none) :
    signTreeS (againU fullUP) seed p l up cache =
      pick p l (auth0Strip (l+1) up).2 cache <$>
        htTreeU (againU fullUP) seed l (htTree l p.nat) (p.leafAt l)
          (htTree (l+1) p.nat) (p.leafAt (l+1)) (auth0Strip (l+1) up).2 := by
  simp only [signTreeS,miss,map_eq_bind_pure_comp]
  refine bind_congr fun t => ?_
  simp only [Function.comp,pick]
  rcases t.top with _ | ⟨q,a⟩ <;> rfl

/-- Precondition after the caller has looked up the cached prefix. -/
def Ready (s : MachineState) (p : HTPos) (F l H : Nat) (up : Node) (cache : PrefixCache) : Prop :=
  match cache.wins.lookup (l,htTree l p.nat) with
  | some _ => s.pc = pc ∧ LR s F l l H p
  | none => s.pc = hsP 88 ∧ LR s F (l+1) (l+1) H p ∧ TR.Target s F l p ∧
    s.getReg .x8 = BitVec.ofNat 64 (auth0Strip (l+1) up).2

def ResultAt (t : MachineState) (p : HTPos) (l : Nat) (cache : PrefixCache)
    (out : Option (Selected × Active × PrefixCache)) : Prop :=
  match cache.wins.lookup (l,htTree l p.nat) with
  | some w => t.pc = pc + 52#64 ∧ ∃ xs, out = some (w,xs,cache) ∧ ActiveAt t l xs
  | none =>
    match out with
    | none => t.pc = hsP 122 ∧ t.getReg .x10 = BitVec.ofNat 64 (l+1)
    | some (w,xs,c) => t.pc = hsP 207 ∧ ActiveAt t l xs ∧ PairAt t ADDR_HT_HEAP (htShape l) w.pair ∧
      WDigs t w.word (htL (l+1)) ∧ WotsOK (l+1) w.word ∧
      t.getMem (BitVec.ofNat 64 (0x1070+8*(l+1))) = 0#64 ∧
      c = {cache with wins := ((l,htTree l p.nat),w) :: cache.wins}

def own (l : Nat) := trCyc l + msCyc l + PC * mTop l + 80
def blocks (l : Nat) := trBl l + mTop l + 1

/-- Both branches fit the fresh-search budget. On a miss the new record is
still in the scratch heap and digit buffer, ready for the caller to commit. -/
theorem signTree_run (hitImg : HitImage) (freshImg : TR.FreshImage) (active : ActiveLeafSpec)
    (hT : HtTreeUSpec) {s : MachineState} {seed : BitVec 128} {gd : GoodDigest}
    {t3 : Scheme.Top} {F l H : Nat} {cache : PrefixCache} {up : Node}
    (hF : Fr F) (hl : l < 3) (env : Env s seed t3 gd) (ready : Ready s gd.pos F l H up cache) :
    SimRun signImage s (signTreeS (againU fullUP) seed gd.pos l up cache) (own l + blocks l)
      (fun t r c => RegsPreserved allClob s t ∧ MemEqOutside (TR.freshR l F) s t ∧
        Cost c (own l) (blocks l) ∧ ResultAt t gd.pos l cache r) := by
  unfold Ready at ready
  rcases e : cache.wins.lookup (l,htTree l gd.pos.nat) with _ | w
  · rw [e] at ready
    obtain ⟨hp,lr,wt,h8⟩ := ready
    have hc : (auth0Strip (l+1) up).2 < htCarryT (l+1) := Nat.mod_lt _ (cT_bd (l := l+1) (by omega)).1
    rw [miss_eq seed up e]
    refine ((TR.tree_round freshImg hT hF hl hp env lr wt h8 hc).map _).conseq
      (by unfold own blocks; omega) ?_
    rintro t _ c ⟨r,⟨regs,mem,cost,post⟩,rfl⟩ _
    refine ⟨regs,mem,cost,?_⟩
    simp only [ResultAt,e,pick]
    unfold TR.Returned at post
    rcases eq : r.top with _ | ⟨q,a⟩
    · rw [eq] at post; exact post
    · rw [eq] at post
      exact ⟨post.1,post.2.1,post.2.2.1,post.2.2.2.1,post.2.2.2.2.1,post.2.2.2.2.2,rfl⟩
  rw [e] at ready
  obtain ⟨hp,lr⟩ := ready
  have hc : 300022 ≤ own l := by
    have : 300022 ≤ trCyc l := by interval_cases l <;> decide
    unfold own; omega
  have hb : 13 + htL l * (htW l - 1) ≤ blocks l := by
    have : 1 ≤ nGrps l := by interval_cases l <;> decide
    unfold blocks trBl
    have := Nat.mul_le_mul_right (12 * (htL l * (htW l - 1) + 1) + 13) this
    omega
  refine (hit_run hitImg active up hF hl hp env lr e).conseq (by omega) ?_
  rintro t r c ⟨p,regs,mem,cost,ok⟩ _
  refine ⟨regs.mono (by decide),fun b h => ?_,cost_mono cost hc hb,by unfold ResultAt; rw [e]; exact ⟨p,ok⟩⟩
  simp only [TR.freshR,TR.finishR,uMem,List.cons_append,List.nil_append] at h
  rngat h
  exact mem b (by unfold hitR; rng; omega)

section Hyb

open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe

/-- Hybrid `TopRun` counterpart of `ActiveLeafSpec` (matching `SgTreeHyb.htLeaf_active_top`). -/
def ActiveLeafSpecTop (actS actK : Nat) : Prop :=
  ∀ (s : MachineState) (_ : s.pc = SG_PC_ht_leaf)
    (l tree lf : Nat) (cs : List Nat) (cb : Word),
    l < 3 → lf < htN l → CBuf cb → CoefAt s cb cs →
    StackMS s 160 → VM_HI + 160 ≤ (s.getReg .x2).toNat →
    s.getReg .x10 = BitVec.ofNat 64 l → s.getReg .x11 = BitVec.ofNat 64 tree →
    s.getReg .x12 = BitVec.ofNat 64 lf → s.getReg .x13 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) →
    s.getReg .x14 = BitVec.ofNat 64 (htL l) → s.getReg .x15 = BitVec.ofNat 64 (htW l - 1) →
    s.getReg .x16 = cb →
    TopRun s (htLeafM l tree lf cs true) actS (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0),
        (0x70000 + 96 * lf, 0x70000 + 96 * lf + 96), (activeBase l, activeBase (l + 1)), stk s 160] ∧
      TreeT.staged t lf r.1 ∧ (∀ x ∈ r.1, InChain x) ∧ ActiveAt t l r.2 ∧
      Cost c actK (htL l * (htW l - 1)))

section
variable (img : HitImage)
include img

theorem b4_run_cold {s : MachineState} (hpc : s.pc = pc) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = SG_PC_hs_coefs ∧ t.getReg .x1 = pc + 12#64 ∧ t.getReg .x14 = coefBufA ∧
      RegsPreserved [.x1, .x14] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, symRun_cold_sound b4 (CodeAt.sub img 0 3 (by decide)) s hpc (by simp [Result.obligsSafe, b4.res, Oblig.allSafe]) (by decide) (by decide),
    by simp only [Result.toState_pc, b4.res, E.eval], rfl, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem b5_run_cold {s : MachineState} {l tree lf : Nat} (hpc : s.pc = pc + 12#64) (hl : l < 4)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l))
    (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) :
    ∃ t, ColdSteps s 10 10 t ∧ t.pc = SG_PC_ht_leaf ∧ t.getReg .x1 = pc + 52#64 ∧ t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧
      t.getReg .x12 = BitVec.ofNat 64 lf ∧ t.getReg .x13 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) ∧ t.getReg .x14 = BitVec.ofNat 64 (htL l) ∧ t.getReg .x15 = BitVec.ofNat 64 (htW l - 1) ∧
      t.getReg .x16 = coefBufA ∧ RegsPreserved [.x1, .x10, .x11, .x12, .x13, .x14, .x15, .x16] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have m2 := mv.chn; have m3 := mv.L; have m4 := mv.w
  simp only [bv_ofNat_add] at m2 m3 m4
  obtain ⟨W, hW⟩ : ∃ W, htW l = W + 1 := ⟨htW l - 1, by have := nums hl; omega⟩
  have := nums hl
  refine ⟨_, symRun_cold_sound b5 (CodeAt.sub img 3 10 (by decide)) s hpc ?_ (by decide) (by decide), by simp only [Result.toState_pc, b5.res, E.eval], rfl, rfl |>.trans h20, rfl |>.trans h21, h22, ?_, ?_, ?_, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, CmpOp.eval,
      bv_ofNat_add, BitVec.add_zero, and_true, b5.res, h27]
    exact ⟨accN0_safe_hi (by omega) (by unfold VM_HI; omega) (by omega),
           accN0_safe_hi (by omega) (by unfold VM_HI; omega) (by omega),
           accN0_safe_hi (by omega) (by unfold VM_HI; omega) (by omega)⟩
  · ev [b5.res, h27, m2]
  · ev [b5.res, h27, m3]
  · simp only [Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, b5.res, h27, bv_ofNat_add 16775792, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl]
    rw [bv_ofNat_add, m4, hW, ofNat_dec (by omega)]; rfl

theorem hit_run_top {actS actK : Nat} (active : ActiveLeafSpecTop actS actK)
    {s : MachineState} {seed : BitVec 128} {gd : GoodDigest}
    {t3 : Scheme.Top} {F l H : Nat} {cache : PrefixCache} {win : Selected} (up : Node)
    (hF : Fr F) (hFlo : VM_HI + 160 ≤ F) (hl : l < 3) (hp : s.pc = pc)
    (env : Env s seed t3 gd) (lr : LR s F l l H gd.pos)
    (hit : cache.wins.lookup (l,htTree l gd.pos.nat) = some win) :
    TopRun s (signTreeS (againU fullUP) seed gd.pos l up cache) (actS + SgFieldHyb.COEFS_STEPS_TOP + 483)
      (fun t r c => t.pc = pc + 52#64 ∧ RegsPreserved callerClob s t ∧ MemEqOutside (hitR l F) s t ∧
        Cost c (actK + SgFieldHyb.COEFS_CYC_TOP + 483) (13 + htL l * (htW l - 1)) ∧ ∃ xs, r = some (win,xs,cache) ∧ ActiveAt t l xs) := by
  obtain ⟨lo,hi,top⟩ := hF.num
  have align := hF.f8
  have hl4 : l < 4 := by omega
  have lf := (pos_nums gd.pos hl4).1
  have lf' := (staging_room.1 l hl4).1
  simp only [signTreeS,hit]
  obtain ⟨t1,s1,p1,v1,v14,r1,m1⟩ := b4_run_cold img hp
  have cr := coef_run_top (ret := pc + 12#64) (by decide) hF (by omega) hl4 (Or.inl rfl : CBuf coefBufA)
    (lr.keep (r1.mono (by decide))) (env.same m1) p1 v1 v14
  have hmid := cr.bind_flat (m₂ := actS + 210) (Q := fun t r c => t.pc = pc + 52#64 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside (hitR l F) s t ∧ Cost c (actK + SgFieldHyb.COEFS_CYC_TOP + 420) (13 + htL l * (htW l - 1)) ∧
      ∃ xs, r = some (win,xs,cache) ∧ ActiveAt t l xs) fun t2 cs c2 ⟨p2, r2, m2, co, hc2⟩ _ => by
    have mt := (env.same m1).frame m2 (by
      simp only [coR,show coefBufA.toNat = 0x5c00 from rfl]
      rng; unfold Free; simp only; omega)
    have R2 : RegsPreserved callerClob s t2 := r1.trans r2 (by decide) (fun _ h => h)
    have L := lr.keep (R2.mono (by decide))
    obtain ⟨t3',s3,p3,w1,w10,w11,w12,w13,w14,w15,w16,r3,m3⟩ :=
      b5_run_cold img p2 hl4 L.x20 L.x21 L.x22 L.x27 (mt.mt hl4)
    have x2 : (t3'.getReg .x2).toNat = F := by rw [r3 _ (by decide), L.x2, bv_ofNat_toNat_of_lt (by omega)]
    have M3 : MemEqOutside [] t2 t3' := fun a _ => m3 a
    have co3 : CoefAt t3' coefBufA cs := ⟨co.pos,co.len,co.lt,fun i h =>
      node_frame M3 (co.mem i h) (by have := co.len; simp only [coefBufA,BitVec.toNat_add,BitVec.toNat_ofNat]; omega) (by simp),
      (m3 _).trans co.last⟩
    have run := (active t3' p3 l _ _ cs coefBufA hl lf (Or.inl rfl) co3
      (by unfold StackMS MS_TAB_END MEMORY_BYTES; rw [x2]; omega) (by rw [x2]; exact hFlo)
      w10 w11 w12 w13 w14 w15 w16).map (fun lv => some (win,lv.2,cache))
    rw [map_eq_bind_pure_comp] at run
    refine (TopRun.steps_then s3 run).conseq (by omega) ?_
    rintro t _ d ⟨c0, c4, _, hc0c, hc0b, _, ⟨lv, ⟨⟨p4, r4, m4⟩, _, _, act, hc4⟩, rfl⟩, _, rfl⟩ _
    rw [w1,show (pc + 52#64) &&& ~~~1#64 = pc + 52#64 from rfl] at p4
    refine ⟨p4,(R2.trans r3 (c := callerClob) (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (fun _ h => h),
      fun b hb => ?_, ?_, lv.2, rfl, act⟩
    · simp only [hitR,coR,stk,x2,show coefBufA.toNat = 0x5c00 from rfl] at hb m2 m4
      rngat hb
      rw [m4 b (by rng; omega),m3,m2 b (by rng; omega),m1]
    · simp only [Cost, ExecCost.add, hc0b, Nat.zero_add, Nat.mul_add] at hc2 hc4 ⊢
      exact ⟨by omega, by omega⟩
  refine (TopRun.steps_then s1 hmid).conseq (by omega) ?_
  rintro t r c ⟨c0, c1, _, hc0c, hc0b, _, ⟨h1, h2, h3, hc1, h5⟩, _, rfl⟩ _
  refine ⟨h1, h2, h3, ?_, h5⟩
  simp only [Cost, ExecCost.add, hc0b, Nat.zero_add] at hc1 ⊢
  exact ⟨by omega, hc1.2⟩

end

theorem signTree_run_top {actS actK : Nat} {trS trK : Nat → Nat}
    (hitImg : HitImage) (freshImg : TR.FreshImage) (active : ActiveLeafSpecTop actS actK)
    (hT : TR.HtTreeUSpecHyb trS trK) {s : MachineState} {seed : BitVec 128} {gd : GoodDigest}
    {t3 : Scheme.Top} {F l H : Nat} {cache : PrefixCache} {up : Node}
    (hF : Fr F) (hFlo : VM_HI + 304 ≤ F) (hl : l < 3)
    (hHitS : actS + SgFieldHyb.COEFS_STEPS_TOP + 483 ≤ trS l + 1326)
    (hHitK : actK + SgFieldHyb.COEFS_CYC_TOP + 483 ≤ trK l + 1326)
    (env : Env s seed t3 gd) (ready : Ready s gd.pos F l H up cache) :
    TopRun s (signTreeS (againU fullUP) seed gd.pos l up cache) (trS l + 1326)
      (fun t r c => RegsPreserved allClob s t ∧ MemEqOutside (TR.freshR l F) s t ∧
        Cost c (trK l + 1326) (blocks l) ∧ ResultAt t gd.pos l cache r) := by
  unfold Ready at ready
  rcases e : cache.wins.lookup (l,htTree l gd.pos.nat) with _ | w
  · rw [e] at ready
    obtain ⟨hp,lr,wt,h8⟩ := ready
    have hc : (auth0Strip (l+1) up).2 < htCarryT (l+1) := Nat.mod_lt _ (cT_bd (l := l+1) (by omega)).1
    rw [miss_eq seed up e]
    refine ((TR.tree_round_top freshImg hT hF hFlo hl hp env lr wt h8 hc).map _).conseq le_rfl ?_
    rintro t _ c ⟨r,⟨regs,mem,cost,post⟩,rfl⟩ _
    refine ⟨regs,mem,cost,?_⟩
    simp only [ResultAt,e,pick]
    unfold TR.Returned at post
    rcases eq : r.top with _ | ⟨q,a⟩
    · rw [eq] at post; exact post
    · rw [eq] at post
      exact ⟨post.1,post.2.1,post.2.2.1,post.2.2.2.1,post.2.2.2.2.1,post.2.2.2.2.2,rfl⟩
  rw [e] at ready
  obtain ⟨hp,lr⟩ := ready
  have hb : 13 + htL l * (htW l - 1) ≤ blocks l := by
    have : 1 ≤ nGrps l := by interval_cases l <;> decide
    unfold blocks trBl
    have := Nat.mul_le_mul_right (12 * (htL l * (htW l - 1) + 1) + 13) this
    omega
  refine (hit_run_top hitImg active up hF (by omega) hl hp env lr e).conseq hHitS ?_
  rintro t r c ⟨p,regs,mem,cost,ok⟩ _
  refine ⟨regs.mono (by decide),fun b h => ?_,cost_mono cost hHitK hb,by unfold ResultAt; rw [e]; exact ⟨p,ok⟩⟩
  simp only [TR.freshR,TR.finishR,uMem,List.cons_append,List.nil_append] at h
  rngat h
  exact mem b (by unfold hitR; rng; omega)

end Hyb

end ShrincsGolfCandidate.S2769.Machine.HtS.Hit

namespace ShrincsGolfCandidate.S2769.Machine.HtS.Offer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

open ShrincsGolfCandidate.S2769.Bud

theorem offer_again (seed : BitVec 128) (gd : GoodDigest) (sib : Node) : ftsOfferU (againU fullUP) seed gd sib =
    ftsOfferU fullUP seed gd sib >>= fun o => match o with
      | none => pure none
      | some (f, d0) => againS0 gd.pos f.top >>= fun _ => pure (some (f, d0)) := by
  unfold ftsOfferU
  simp only [bind_assoc]
  refine bind_congr fun x => ?_
  rcases x with ⟨tops, g, eds⟩
  simp only [againU, bind_assoc]
  refine bind_congr fun o => ?_
  rcases o with _ | ⟨q, a⟩
  · simp
  · simp [againS0, upCtx, nodesOf, openFts]


theorem with_digits (seed : BitVec 128) (gd : GoodDigest) (up : Node)
    {s : MachineState} {m : Nat} {P : MachineState → Option (FtsOut × List Nat) → ExecCost → Prop}
    (h : SimRun signImage s (ftsOfferU fullUP seed gd up) m P) :
    SimRun signImage s (ftsOfferU fullUP seed gd up) m
      (fun t o c => P t o c ∧ ∀ f ds, o = some (f,ds) → WotsOK 0 ds) := by
  unfold ftsOfferU at h ⊢
  generalize ftsRoundsM seed gd ROUNDS [] = rounds at h ⊢
  refine SimRun.inv (Q := fun r => ∀ f ds, r = some (f,ds) → WotsOK 0 ds) h ?_
  refine (Out.all rounds).bind fun x _ => ?_
  rcases x with ⟨tops,g,eds⟩
  refine (TR.full_acc _ _ _ _).bind fun r ok => ?_
  rcases r with _ | ⟨q,a⟩
  · exact fun _ _ e => by cases e
  intro f ds e
  cases e
  exact TR.acc_word (by decide) (ok q a rfl)

def offerCode : List (BitVec 32) := [
  0x000052b7#32, 0x90028293#32, 0x00cb1313#32, 0x00436313#32,
  0x0062b023#32, 0x0152b423#32, 0x0202b823#32, 0x0202bc23#32,
  0x0682b023#32, 0x07b2b423#32, 0x038db303#32, 0x0662b823#32,
  0x00d00313#32, 0x0662bc23#32, 0x0802b823#32, 0xe79fe0ef#32,
  0xbc080863#32, 0x06a13423#32, 0x06b13823#32, 0x06c13c23#32,
  0x08d13023#32, 0x08e13423#32, 0x08f13823#32, 0xbd4ff06f#32]
abbrev OfferImage := CodeAt signImage offerPC offerCode
abbrev retPC := offerPC + 64#64

shrincs_block setup := symRun { noAlias := true } (offerCode.take 16) offerPC 60
shrincs_block checkF := symRun {} ((offerCode.drop 16).take 1) retPC 60
shrincs_block saveF := symRun { noAlias := true } ((offerCode.drop 17).take 7) (offerPC + 68#64) 60

section
variable (img : OfferImage)
include img

theorem setup_run {s : MachineState} {p : HTPos} {F cr : Nat} (hp : s.pc = offerPC)
    (lr : LR s F 0 0 (topH 0) p) (x8 : s.getReg .x8 = BitVec.ofNat 64 cr)
    (mt : MetaV s (BitVec.ofNat 64 RODATA_LO) 0) :
    ∃ t, Steps signImage s 16 16 t ∧ t.pc = SG_PC_bgs_sign ∧ t.getReg .x1 = retPC ∧
      UBFAt t (htTree 0 p.nat) (p.leafAt 0) cr (BitVec.ofNat 64 RODATA_LO) ∧
      RegsPreserved [.x1,.x5,.x6] s t ∧ MemEqOutside [(0x4900,0x49b8)] s t := by
  have x21 := lr.x21
  have x22 := lr.x22
  have x27 : s.getReg .x27 = BitVec.ofNat 64 RODATA_LO := lr.x27
  have hm : s.getMem (BitVec.ofNat 64 (RODATA_LO+56)) = BitVec.ofNat 64 (mTop 4) := mt.cap
  have lf := leaf_lt p (l := 0) (by decide)
  have eo : BitVec.ofNat 64 (p.leafAt 0) <<< 12 ||| 4#64 = BitVec.ofNat 64 (4 + p.leafAt 0 * 2^12) := by
    rw [BitVec.or_comm, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  have hR : RODATA_LO = 16775792 := rfl
  rw [hR] at x27 hm ⊢
  refine ⟨_,symRun_sound setup (CodeAt.sub img 0 16 (by decide)) s hp ?_,rfl,rfl,?_,
    SymState.regsPreserved rfl _ _,memOne (by decide) fun b hb => ?_⟩
  · ev [setup.res,x27]; decide
  · constructor <;> ev [setup.res,x27,x21,x22,x8,ubA,ADDR_UB,TR.rsh12,eo,hm] <;> simp [SKIP_K]
  · have h : ∀ n : Nat, 0x4900 ≤ n → n < 0x49b8 → b ≠ BitVec.ofNat 64 n := hb
    ev [setup.res,x27,x21,x22,x8,TR.rsh12,eo,hm]
    simp [h]

theorem check_run {s : MachineState} {v : Nat} (hp : s.pc = retPC)
    (hv : v < 2) (x16 : s.getReg .x16 = BitVec.ofNat 64 v) :
    ∃ t, Steps signImage s 1 1 t ∧ t.pc = (if v = 0 then hsP 122 else offerPC + 68#64) ∧
      RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_,symRun_sound checkF (CodeAt.sub img 16 1 (by decide)) s hp trivial,?_,
    SymState.regsPreserved rfl _ _,fun _ => rfl⟩
  interval_cases v <;> ev [checkF.res,x16] <;> decide

theorem save_run {s : MachineState} {F : Nat} {msg : Node × Node} (hp : s.pc = offerPC + 68#64)
    (hF : Fr F) (x2 : s.getReg .x2 = BitVec.ofNat 64 F)
    (a : NodeRegs s .x10 .x11 .x12 msg.1) (b : NodeRegs s .x13 .x14 .x15 msg.2) :
    ∃ t, Steps signImage s 7 7 t ∧ t.pc = hsP 130 ∧ FM t F msg ∧ RegsPreserved [] s t ∧
      MemEqOutside [(F+104,F+152)] s t := by
  obtain ⟨lo,hi,top⟩ := hF.num
  have align := hF.f8
  obtain ⟨x10,x11,x12⟩ := a
  obtain ⟨x13,x14,x15⟩ := b
  refine ⟨_,symRun_sound saveF (CodeAt.sub img 17 7 (by decide)) s hp ?_,rfl,?_,
    SymState.regsPreserved rfl _ _,memOne (by omega) fun z hz => ?_⟩
  · ev [saveF.res,x2]
    exact ⟨accN0 (by omega) (by omega),accN0 (by omega) (by omega),accN0 (by omega) (by omega),
      accN0 (by omega) (by omega),accN0 (by omega) (by omega),accN0 (by omega) (by omega)⟩
  · constructor <;> ev [saveF.res,x2,x10,x11,x12,x13,x14,x15] <;> split_ifs <;> try rfl
    all_goals rename_i he; exact (ofNat_ne (by omega) (by omega) (by omega) he).elim
  · ev [saveF.res,x2]
    repeat rw [if_neg (hz _ (by omega) (by omega))]


def offerR (F u : Nat) : List (Nat × Nat) :=
  [(0x1000,0x1060),(0x1070,0x1078),(0x1240,0x1310),(0x1a40,0x1a48),
   (slotA 0,slotA 47),(mnodeA 0,mnodeA u),(0x4500,0x4540),(ADDR_UB,ADDR_UB+0xb8),
   (0x5c200,0x5c600),(0xa0000,0xf0000),(MS_STATE,0x620000),(0x640000,0x740000),
   (F-272,F),(F+104,F+152)]

omit img in
theorem saved {s t : MachineState} {gd : GoodDigest} {f : FtsOut} {F : Nat}
    (hF : Fr F) (h : FtsInMem s gd f)
    (m : MemEqOutside ((F+104,F+152) :: ag0R) s t) : FtsInMem t gd f := by
  obtain ⟨lo,hi,top⟩ := hF.num
  have ⟨_,_,_,hu,hd,_⟩ := pos_nums gd.pos (l := 0) (by decide)
  unfold pEnd at hd
  unfold ag0R at m
  refine ⟨node_frame m h.guard (by decide) (by rng; unfold slotA; omega),
    fun i hi => node_frame m (h.edges i hi) (by unfold slotA; omega) (by rng; unfold slotA; omega),
    fun k hk => node_frame m (h.path k hk) (by unfold mnodeA; omega) (by rng; unfold mnodeA; omega),?_⟩
  have n := h.nonce
  rw [NonceAt,non_addr] at n ⊢
  exact (fr m (by decide) (by rng; omega)).trans n

set_option maxHeartbeats 450000 in
/-- After taking the carry from the selected layer-zero sibling, offer the F top
and issue the extra query only when the joint search succeeds. -/
theorem offer_run (bg : BgsSpec) {s : MachineState} {gd : GoodDigest} {seed : BitVec 128}
    {t3 : Scheme.Top} {F : Nat} {up : Node} (hF : Fr F) (hp : s.pc = offerPC)
    (env : Env s seed t3 gd) (lr : LR s F 0 0 (topH 0) gd.pos)
    (x8 : s.getReg .x8 = BitVec.ofNat 64 (auth0Strip 0 up).2) :
    SimRun signImage s (ftsOfferU (againU fullUP) seed gd up) (BG_OWN + BG_BL + 54)
      (fun t o c => RegsPreserved allClob s t ∧ MemEqOutside (offerR F gd.pos.uLog) s t ∧
        Cost c (BG_OWN + 54) (BG_BL + 1) ∧
        match o with
        | none => t.pc = hsP 122
        | some (f,ds) => t.pc = hsP 207 ∧ FtsInMem t gd f ∧ Got t 0 0 ds) := by
  obtain ⟨lo,hi,top⟩ := hF.num
  have align := hF.f8
  have hR : RO_MS = 0xffe7f0 := rfl
  have ro : RODATA_LO = 0xfffa70 := rfl
  have hl : 0 < 4 := by decide
  obtain ⟨u,st,pc,x1,ub,r1,m1⟩ := setup_run img hp lr x8 (env.mt hl)
  have e := env.frame m1 (by rng; unfold Free; simp only; omega)
  have sp : (u.getReg .x2).toNat = F := by rw [r1 _ (by decide),lr.x2,bv_ofNat_toNat_of_lt (by omega)]
  have run := bg u seed gd up _ pc e.ro e.ms e.gd e.seed ub
    ⟨meta_of_ro e.ro hl,by decide,by rw [sp,show (BitVec.ofNat 64 RODATA_LO).toNat = RODATA_LO from rfl]; omega,
      by decide,e.dp 0 hl⟩ (by unfold StackMS MS_TAB_END MEMORY_BYTES; rw [sp]; omega) (by omega)
  have run := with_digits seed gd up run
  rw [offer_again]
  generalize ftsOfferU fullUP seed gd up = ideal at run ⊢
  generalize BG_OWN = T at run ⊢
  generalize BG_BL = B at run ⊢
  refine srun st (SimRun.bind_flat (m₂ := 38) run ?_) (by omega)
  rintro v o c ⟨⟨⟨pv,rv,mv⟩,cv,hout⟩,ok⟩ _
  rw [x1,show retPC &&& ~~~1#64 = retPC from rfl] at pv
  rw [stk,sp] at mv
  have R : RegsPreserved callerClob s v := r1.trans rv (by decide) (fun _ h => h)
  have M : MemEqOutside (offerR F gd.pos.uLog) s v := fun a ha => by
    unfold offerR ADDR_UB at ha
    rngat ha
    rw [mv a (by unfold ADDR_UB; rng; omega),m1 a (by rng; omega)]
  rcases o with _ | ⟨f,ds⟩
  · obtain ⟨t,z,pt,rt,mt⟩ := check_run img (v := 0) pv (by decide) hout
    exact sdone z ⟨R.trans rt (by decide) (by decide),fun a ha => (mt a).trans (M a ha),
      cost_mono (cost_pre (cost_add cv (cost_st 1 1))) (by omega) (by omega),pt⟩ (by decide)
  obtain ⟨one,a,b,fts,wd,ka,kb⟩ := hout
  obtain ⟨w,z,pw,rw',mw⟩ := check_run img (v := 1) pv (by decide) one
  have L := lr.keep (R.trans rw' (by decide) (by decide))
  obtain ⟨x,j,px,fm,rx,mx⟩ := save_run img (msg := f.top) pw hF L.x2
    ⟨(rw' _ (by decide)).trans a.1,(rw' _ (by decide)).trans a.2.1,(rw' _ (by decide)).trans a.2.2⟩
    ⟨(rw' _ (by decide)).trans b.1,(rw' _ (by decide)).trans b.2.1,(rw' _ (by decide)).trans b.2.2⟩
  have MX : MemEqOutside [(F+104,F+152)] v x := fun a ha => (mx a ha).trans (mw a)
  have WX := wdigs_frame MX wd (by decide) (by rng; omega)
  have q := (ag0_spec x gd f.top F ds hF px fm ka kb (L.keep (rx.mono (by decide))) WX
    (TR.digs_lt hl (ok f ds rfl))).map (fun _ => some (f,ds))
  rw [map_eq_bind_pure_comp] at q
  refine srun (z.trans j) (q.conseq le_rfl ?_) le_rfl
  rintro t _ d ⟨_,⟨pt,_,got,rt,mt,ct⟩,rfl⟩ _
  have K : MemEqOutside ((F+104,F+152) :: ag0R) v t := fun a ha => by
    rw [mt a (fun x hx => ha x (List.mem_cons_of_mem _ hx)),MX a (by simp only [List.forall_mem_singleton]; exact ha _ (List.mem_cons_self ..))]
  refine ⟨((R.trans rw' (c := callerClob) (fun _ h => h) (by decide)).trans rx (c := callerClob)
    (fun _ h => h) (by decide)).trans rt (by decide) (fun _ h => h),fun a ha => ?_,
    cost_mono (cost_pre (cost_add cv (cost_pre ct))) (by omega) le_rfl,pt,saved hF fts K,got⟩
  rw [K a, M a ha]
  unfold offerR at ha
  unfold ag0R
  rngat ha
  omega

end

section Hyb

open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe

private theorem topRun_inv_offer {g : MachineState} {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop} {Q : α → Prop}
    (hr : TopRun g ideal m P) (hq : PathInv Q ideal) :
    TopRun g ideal m (fun t a c => P t a c ∧ Q a) :=
  fun h0 hm0 => (hr h0 hm0).inv hq |>.conseq le_rfl fun _ _ _ ⟨⟨g', hm', hp⟩, hqa⟩ _ => ⟨g', hm', hp, hqa⟩

theorem with_digits_top (seed : BitVec 128) (gd : GoodDigest) (up : Node)
    {s : MachineState} {m : Nat} {P : MachineState → Option (FtsOut × List Nat) → ExecCost → Prop}
    (h : TopRun s (ftsOfferU fullUP seed gd up) m P) :
    TopRun s (ftsOfferU fullUP seed gd up) m
      (fun t o c => P t o c ∧ ∀ f ds, o = some (f,ds) → WotsOK 0 ds) := by
  unfold ftsOfferU at h ⊢
  generalize ftsRoundsM seed gd ROUNDS [] = rounds at h ⊢
  refine topRun_inv_offer (Q := fun r => ∀ f ds, r = some (f,ds) → WotsOK 0 ds) h ?_
  refine (Out.all rounds).bind fun x _ => ?_
  rcases x with ⟨tops,g,eds⟩
  refine (TR.full_acc _ _ _ _).bind fun r ok => ?_
  rcases r with _ | ⟨q,a⟩
  · exact fun _ _ e => by cases e
  intro f ds e
  cases e
  exact TR.acc_word (by decide) (ok q a rfl)

/-- Parameterized `TopRun` counterpart of `IfaceSign.BgsSpec` (safe stack `VM_HI + 272 ≤ sp`). -/
def BgsSpecTop (bgS bgK : Nat) : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (gd : GoodDigest) (sib : Node) (m : Word),
    s.pc = SG_PC_bgs_sign → RodataAt s → MsTabs s → DigestInMem s gd → SkSeedInMem s seed →
    UBFAt s (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) (auth0Strip 0 sib).2 m → Up0At s m →
    StackMS s 272 → VM_HI + 272 ≤ (s.getReg .x2).toNat → (s.getReg .x2).toNat ≤ RO_MS →
    TopRun s (ftsOfferU fullUP seed gd sib) bgS (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1240, 0x1310), (0x1a40, 0x1a48), (slotA 0, slotA 47), (mnodeA 0, mnodeA gd.pos.uLog), (0x4500, 0x4540),
        (ADDR_UB, ADDR_UB + 0xb8), (0x5c200, 0x5c600), (0xa0000, 0xf0000), (MS_STATE, 0x620000), (0x640000, 0x740000), stk s 272] ∧
      Cost c bgK BG_BL ∧
      match r with
      | none => t.getReg .x16 = 0#64
      | some (f, d0) => t.getReg .x16 = 1#64 ∧ NodeRegs t .x10 .x11 .x12 f.top.1 ∧ NodeRegs t .x13 .x14 .x15 f.top.2 ∧ FtsInMem t gd f ∧ WDigs t d0 (htL 0) ∧
          InMerkle f.top.1 ∧ InMerkle f.top.2)

section
variable (img : OfferImage)
include img

theorem setup_run_cold {s : MachineState} {p : HTPos} {F cr : Nat} (hp : s.pc = offerPC)
    (lr : LR s F 0 0 (topH 0) p) (x8 : s.getReg .x8 = BitVec.ofNat 64 cr)
    (mt : MetaV s (BitVec.ofNat 64 RODATA_LO) 0) :
    ∃ t, ColdSteps s 16 16 t ∧ t.pc = SG_PC_bgs_sign ∧ t.getReg .x1 = retPC ∧
      UBFAt t (htTree 0 p.nat) (p.leafAt 0) cr (BitVec.ofNat 64 RODATA_LO) ∧
      RegsPreserved [.x1,.x5,.x6] s t ∧ MemEqOutside [(0x4900,0x49b8)] s t := by
  have x21 := lr.x21
  have x22 := lr.x22
  have x27 : s.getReg .x27 = BitVec.ofNat 64 RODATA_LO := lr.x27
  have hm : s.getMem (BitVec.ofNat 64 (RODATA_LO+56)) = BitVec.ofNat 64 (mTop 4) := mt.cap
  have lf := leaf_lt p (l := 0) (by decide)
  have eo : BitVec.ofNat 64 (p.leafAt 0) <<< 12 ||| 4#64 = BitVec.ofNat 64 (4 + p.leafAt 0 * 2^12) := by
    rw [BitVec.or_comm, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  have hR : RODATA_LO = 16775792 := rfl
  rw [hR] at x27 hm ⊢
  refine ⟨_,symRun_cold_sound setup (CodeAt.sub img 0 16 (by decide)) s hp ?_ (by decide) (by decide),rfl,rfl,?_,
    SymState.regsPreserved rfl _ _,memOne (by decide) fun b hb => ?_⟩
  · simp only [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, CmpOp.eval,
      bv_ofNat_add, BitVec.add_zero, and_true, setup.res, x27]; decide
  · constructor <;> ev [setup.res,x27,x21,x22,x8,ubA,ADDR_UB,TR.rsh12,eo,hm] <;> simp [SKIP_K]
  · have h : ∀ n : Nat, 0x4900 ≤ n → n < 0x49b8 → b ≠ BitVec.ofNat 64 n := hb
    ev [setup.res,x27,x21,x22,x8,TR.rsh12,eo,hm]
    simp [h]

theorem check_run_cold {s : MachineState} {v : Nat} (hp : s.pc = retPC)
    (hv : v < 2) (x16 : s.getReg .x16 = BitVec.ofNat 64 v) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = (if v = 0 then hsP 122 else offerPC + 68#64) ∧
      RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_,symRun_cold_sound checkF (CodeAt.sub img 16 1 (by decide)) s hp trivial (by decide) (by decide),?_,
    SymState.regsPreserved rfl _ _,fun _ => rfl⟩
  interval_cases v <;> ev [checkF.res,x16] <;> decide

theorem save_run_cold {s : MachineState} {F : Nat} {msg : Node × Node} (hp : s.pc = offerPC + 68#64)
    (hF : Fr F) (hFlo : VM_HI ≤ F) (x2 : s.getReg .x2 = BitVec.ofNat 64 F)
    (a : NodeRegs s .x10 .x11 .x12 msg.1) (b : NodeRegs s .x13 .x14 .x15 msg.2) :
    ∃ t, ColdSteps s 7 7 t ∧ t.pc = hsP 130 ∧ FM t F msg ∧ RegsPreserved [] s t ∧
      MemEqOutside [(F+104,F+152)] s t := by
  obtain ⟨lo,hi,top⟩ := hF.num
  have align := hF.f8
  obtain ⟨x10,x11,x12⟩ := a
  obtain ⟨x13,x14,x15⟩ := b
  refine ⟨_,symRun_cold_sound saveF (CodeAt.sub img 17 7 (by decide)) s hp ?_ (by decide) (by decide),rfl,?_,
    SymState.regsPreserved rfl _ _,memOne (by omega) fun z hz => ?_⟩
  · simp only [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, CmpOp.eval,
      bv_ofNat_add, BitVec.add_zero, and_true, saveF.res, x2]
    exact ⟨accN0_safe_hi (by omega) (by omega) (by omega), accN0_safe_hi (by omega) (by omega) (by omega),
           accN0_safe_hi (by omega) (by omega) (by omega), accN0_safe_hi (by omega) (by omega) (by omega),
           accN0_safe_hi (by omega) (by omega) (by omega), accN0_safe_hi (by omega) (by omega) (by omega)⟩
  · constructor <;> ev [saveF.res,x2,x10,x11,x12,x13,x14,x15] <;> split_ifs <;> try rfl
    all_goals rename_i he; exact (ofNat_ne (by omega) (by omega) (by omega) he).elim
  · ev [saveF.res,x2]
    repeat rw [if_neg (hz _ (by omega) (by omega))]

set_option maxHeartbeats 800000 in
theorem offer_run_top {bgS bgK : Nat} (bg : BgsSpecTop bgS bgK) {s : MachineState} {gd : GoodDigest} {seed : BitVec 128}
    {t3 : Scheme.Top} {F : Nat} {up : Node} (hF : Fr F) (hFlo : VM_HI + 272 ≤ F) (hp : s.pc = offerPC)
    (env : Env s seed t3 gd) (lr : LR s F 0 0 (topH 0) gd.pos)
    (x8 : s.getReg .x8 = BitVec.ofNat 64 (auth0Strip 0 up).2) :
    TopRun s (ftsOfferU (againU fullUP) seed gd up) (bgS + 1074)
      (fun t o c => RegsPreserved allClob s t ∧ MemEqOutside (offerR F gd.pos.uLog) s t ∧
        Cost c (bgK + 1074) (BG_BL + 1) ∧
        match o with
        | none => t.pc = hsP 122
        | some (f,ds) => t.pc = hsP 207 ∧ FtsInMem t gd f ∧ Got t 0 0 ds) := by
  obtain ⟨lo,hi,top⟩ := hF.num
  have align := hF.f8
  have hR : RO_MS = 0xffe7f0 := rfl
  have ro : RODATA_LO = 0xfffa70 := rfl
  have hl : 0 < 4 := by decide
  obtain ⟨u,st,pc,x1,ub,r1,m1⟩ := setup_run_cold img hp lr x8 (env.mt hl)
  have e := env.frame m1 (by rng; unfold Free; simp only; omega)
  have sp : (u.getReg .x2).toNat = F := by rw [r1 _ (by decide),lr.x2,bv_ofNat_toNat_of_lt (by omega)]
  have run := bg u seed gd up _ pc e.ro e.ms e.gd e.seed ub
    ⟨meta_of_ro e.ro hl,by decide,by rw [sp,show (BitVec.ofNat 64 RODATA_LO).toNat = RODATA_LO from rfl]; omega,
      by decide,e.dp 0 hl⟩ (by unfold StackMS MS_TAB_END MEMORY_BYTES; rw [sp]; omega) (by rw [sp]; exact hFlo) (by omega)
  have run := with_digits_top seed gd up run
  have hmid : TopRun u (ftsOfferU (againU fullUP) seed gd up) (bgS + 738)
      (fun t o c => RegsPreserved allClob s t ∧ MemEqOutside (offerR F gd.pos.uLog) s t ∧
        Cost c (bgK + 738) (BG_BL + 1) ∧
        match o with
        | none => t.pc = hsP 122
        | some (f,ds) => t.pc = hsP 207 ∧ FtsInMem t gd f ∧ Got t 0 0 ds) := by
    rw [offer_again]
    refine run.bind_flat (m₂ := 738) fun v o c1 ⟨⟨⟨pv, rv, mv⟩, cv, hout⟩, ok⟩ _ => ?_
    rw [x1,show retPC &&& ~~~1#64 = retPC from rfl] at pv
    rw [stk,sp] at mv
    have R : RegsPreserved callerClob s v := r1.trans rv (by decide) (fun _ h => h)
    have M : MemEqOutside (offerR F gd.pos.uLog) s v := fun a ha => by
      unfold offerR ADDR_UB at ha
      rngat ha
      rw [mv a (by unfold ADDR_UB; rng; omega),m1 a (by rng; omega)]
    rcases o with _ | ⟨f,ds⟩
    · obtain ⟨t,z,pt,rt,mt⟩ := check_run_cold img (v := 0) pv (by decide) hout
      refine (TopRun.of_cold_steps_val z none).conseq (m₂ := 738) (by decide) ?_
      rintro _ _ c2 ⟨rfl, rfl, _, hc2c, hc2b, _⟩ _
      refine ⟨R.trans rt (by decide) (by decide), fun a ha => (mt a).trans (M a ha), ?_, pt⟩
      simp only [Cost, ExecCost.add, hc2b, Nat.add_zero] at cv ⊢
      exact ⟨by omega, by omega⟩
    obtain ⟨one,a,b,fts,wd,ka,kb⟩ := hout
    obtain ⟨w,z,pw,rw',mw⟩ := check_run_cold img (v := 1) pv (by decide) one
    have L := lr.keep (R.trans rw' (by decide) (by decide))
    obtain ⟨x,j,px,fm,rx,mx⟩ := save_run_cold img (msg := f.top) pw hF (by omega) L.x2
      ⟨(rw' _ (by decide)).trans a.1,(rw' _ (by decide)).trans a.2.1,(rw' _ (by decide)).trans a.2.2⟩
      ⟨(rw' _ (by decide)).trans b.1,(rw' _ (by decide)).trans b.2.1,(rw' _ (by decide)).trans b.2.2⟩
    have MX : MemEqOutside [(F+104,F+152)] v x := fun a ha => (mx a ha).trans (mw a)
    have WX := wdigs_frame MX wd (by decide) (by rng; omega)
    have q := (ag0_spec_top x gd f.top F ds hF (by omega) px fm ka kb (L.keep (rx.mono (by decide))) WX
      (TR.digs_lt hl (ok f ds rfl))).map (fun _ => some (f,ds))
    rw [map_eq_bind_pure_comp] at q
    refine (TopRun.steps_then (z.trans j) q).conseq (m₂ := 738) (by decide) ?_
    rintro t _ d ⟨c0, c2, _, hc0c, hc0b, _, ⟨_, ⟨pt, _, got, rt, mt, ct⟩, rfl⟩, _, rfl⟩ _
    have K : MemEqOutside ((F+104,F+152) :: ag0R) v t := fun a ha => by
      rw [mt a (fun x hx => ha x (List.mem_cons_of_mem _ hx)),MX a (by simp only [List.forall_mem_singleton]; exact ha _ (List.mem_cons_self ..))]
    refine ⟨((R.trans rw' (c := callerClob) (fun _ h => h) (by decide)).trans rx (c := callerClob)
      (fun _ h => h) (by decide)).trans rt (by decide) (fun _ h => h), fun a ha => ?_, ?_, pt, saved hF fts K, got⟩
    · rw [K a, M a ha]
      unfold offerR at ha
      unfold ag0R
      rngat ha
      omega
    · simp only [Cost, ExecCost.add, hc0b, Nat.zero_add, Nat.mul_add] at cv ct ⊢
      exact ⟨by omega, by omega⟩
  refine (TopRun.steps_then st hmid).conseq (by omega) ?_
  rintro t o c ⟨c0, c1, _, hc0c, hc0b, _, ⟨h1, h2, hc1, h4⟩, _, rfl⟩ _
  refine ⟨h1, h2, ?_, h4⟩
  simp only [Cost, ExecCost.add, hc0b, Nat.zero_add] at hc1 ⊢
  exact ⟨by omega, hc1.2⟩

end

end Hyb
end ShrincsGolfCandidate.S2769.Machine.HtS.Offer
