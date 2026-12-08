import ShrincsGolfCandidate.S2795.Machine.HtSignLayers

/-! # Lane S3: entry and exit of `ht_sign`, and its four layers -/

namespace ShrincsGolfCandidate.S2795.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Entry and exit -/

def svR : List Reg := [.x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

/-- The registers of `s` are saved at `F`. -/
def Sv (s t : MachineState) (F : Nat) : Prop := ∀ i < 13, t.getMem (BitVec.ofNat 64 (F + 8 * i)) = s.getReg (svR.getD i .x1)

theorem spk (F k : Nat) : BitVec.ofNat 64 (F + 192) + BitVec.ofNat 64 (18446744073709551424 + k) = BitVec.ofNat 64 (F + k) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_add (n := 64) 18446744073709551424 k, BitVec.ofNat_add (n := 64) F k, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 192),
    show BitVec.ofNat 64 192 + BitVec.ofNat 64 18446744073709551424 = 0#64 by decide, BitVec.zero_add]

theorem b0_run {s : MachineState} {F : Nat} {msg : Node × Node} (hpc : s.pc = SG_PC_ht_sign) (hF8 : F % 8 = 0) (hF : F + 192 ≤ 2 ^ 24) (h2 : s.getReg .x2 = BitVec.ofNat 64 (F + 192))
    (hL : NodeRegs s .x10 .x11 .x12 msg.1) (hR : NodeRegs s .x13 .x14 .x15 msg.2) :
    ∃ t, Steps signImage s 21 21 t ∧ t.pc = hsP 21 ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧ t.getReg .x20 = BitVec.ofNat 64 0 ∧ Sv s t F ∧ FM t F msg ∧
      RegsPreserved [.x2, .x20] s t ∧ MemEqOutside [(F, F + 152)] s t := by
  have ac : ∀ k : Nat, k % 8 = 0 → k < 184 → accessValid (BitVec.ofNat 64 (F + k)) 8 = true := fun k h1 h2 => accN0 (by omega) (by omega)
  have ac0 : accessValid (BitVec.ofNat 64 F) 8 = true := ac 0 rfl (by decide)
  have q0 : ∀ j : Nat, 0 < j → j < 200 → (BitVec.ofNat 64 F = BitVec.ofNat 64 (F + j)) = False := fun j h0 hj => eq_false (ofNat_ne (by omega) (by omega) (by omega))
  have hi64 : F + 152 < 2 ^ 64 := by omega
  have e := spk F
  have q : ∀ i j : Nat, i < 200 → j < 200 → (BitVec.ofNat 64 (F + i) = BitVec.ofNat 64 (F + j) ↔ i = j) := fun i j hi hj =>
    ⟨fun h => by by_contra hne; exact ofNat_ne (by omega) (by omega) (by omega) h, fun h => by rw [h]⟩
  have e0 := e 0; have e1 := e 8; have e2 := e 16; have e3 := e 24; have e4 := e 32; have e5 := e 40; have e6 := e 48; have e7 := e 56; have e8 := e 64; have e9 := e 72
  have e10 := e 80; have e11 := e 88; have e12 := e 96; have e13 := e 104; have e14 := e 112; have e15 := e 120; have e16 := e 128; have e17 := e 136; have e18 := e 144
  simp only [Nat.reduceAdd, Nat.add_zero] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18
  have st := hs_steps 0 21 b0 (by decide) s (hpc.trans (by decide)) (by
    simp only [Result.obligs, b0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h2, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18]
    simp [ac, ac0])
  refine ⟨_, st, by simp only [Result.toState_pc, b0.res, E.eval]; decide, ?_, rfl, ?_, ?_, SymState.regsPreserved rfl s _, memOne hi64 fun a ha => ?_⟩
  · simp only [Result.toState_getReg, b0.res, RegFile.get, E.eval, BinOp.eval, h2, e0]
  · intro i hi
    interval_cases i <;>
      simp only [Result.toState_getMem, b0.res, memEval, Addr.eval, E.eval, BinOp.eval, h2, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18,
        Nat.mul_zero, Nat.add_zero, Nat.reduceMul] <;> simp [q, q0, svR]
  · constructor <;>
      simp only [Result.toState_getMem, b0.res, memEval, Addr.eval, E.eval, BinOp.eval, h2, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18] <;>
      simp [q, hL.1, hL.2.1, hL.2.2, hR.1, hR.2.1, hR.2.2]
  · have k : ∀ n : Nat, n < 152 → a ≠ BitVec.ofNat 64 (F + n) := fun n hn => ha _ (Nat.le_add_right _ _) (Nat.add_lt_add_left hn _)
    have k0 : a ≠ BitVec.ofNat 64 F := k 0 (by decide)
    simp only [Result.toState_getMem, b0.res, memEval, Addr.eval, E.eval, BinOp.eval, h2, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18]
    simp [k, k0]

theorem b19_run {s : MachineState} (hpc : s.pc = hsP 218) : ∃ t, Steps signImage s 1 1 t ∧ t.pc = hsP 219 ∧ t.getReg .x10 = -1 ∧ RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, hs_steps 218 1 b19 (by decide) s hpc (by simp [Result.obligs, b19.res, Oblig.all]), by simp only [Result.toState_pc, b19.res, E.eval]; decide, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem exit_run {s0 s : MachineState} {F : Nat} (hpc : s.pc = hsP 219) (hF8 : F % 8 = 0) (hF : F + 192 ≤ 2 ^ 24) (h0 : s0.getReg .x2 = BitVec.ofNat 64 (F + 192))
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (hs : Sv s0 s F) (hr : RegsPreserved (.x2 :: allClob) s0 s) :
    ∃ t, Steps signImage s 17 17 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = s.getReg .x10 ∧ RegsPreserved callerClob s0 t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, st, pt, v5, r1, m1⟩ : ∃ t, Steps signImage s 2 2 t ∧ t.pc = SG_PC_restore ∧ t.getReg .x5 = BitVec.ofNat 64 (F + 192) ∧ RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a :=
    ⟨_, hs_steps 219 2 b20 (by decide) s hpc (by simp [Result.obligs, b20.res, Oblig.all]), by simp only [Result.toState_pc, b20.res, E.eval], by ev [b20.res, h2],
      SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  have h2' : t.getReg .x2 = BitVec.ofNat 64 F := (r1 _ (by decide)).trans h2
  have hs' : Sv s0 t F := fun i hi => (m1 _).trans (hs i hi)
  have g := fun i hi => hs' i hi
  have g0 := g 0 (by decide); have g1 := g 1 (by decide); have g2 := g 2 (by decide); have g3 := g 3 (by decide); have g4 := g 4 (by decide); have g5 := g 5 (by decide)
  have g6 := g 6 (by decide); have g7 := g 7 (by decide); have g8 := g 8 (by decide); have g9 := g 9 (by decide); have g10 := g 10 (by decide); have g11 := g 11 (by decide)
  have g12 := g 12 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12
  have su := symRun_sound b21 codeAt_SG_restore t pt (by
    ev [b21.res, h2']
    repeat' first | trivial | exact accN0 (by omega) (by omega) | refine ⟨?_, ?_⟩)
  have hp : RegsPreserved (.x2 :: .x5 :: svR) t (b21.res.toState t) := SymState.regsPreserved rfl t _
  refine ⟨_, st.trans su, ?_, (hp _ (by decide)).trans (r1 _ (by decide)), ?_, fun a => (SymState.memEq_of_nil rfl t _ a).trans (m1 a)⟩
  · ev [b21.res, h2', g0]; rfl
  · intro r hrc
    by_cases hm : r ∈ Reg.x2 :: svR
    · simp only [svR, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · ev [b21.res, v5, h0]
      · exact absurd (by decide) hrc
      all_goals ev [b21.res, h2', g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12]; rfl
    · have h5 : r ≠ .x5 := by rintro rfl; exact hrc (by decide)
      have hn : r ∉ Reg.x2 :: .x5 :: svR := by simp only [List.mem_cons, not_or] at hm ⊢; exact ⟨hm.1, h5, hm.2⟩
      rw [hp r hn, r1 r (by simpa using h5), hr r ?_]
      revert hrc hm; cases r <;> decide

end ShrincsGolfCandidate.S2795.Machine.HtS
