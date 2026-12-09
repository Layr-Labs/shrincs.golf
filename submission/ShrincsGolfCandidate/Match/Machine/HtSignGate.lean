import ShrincsGolfCandidate.Match.Machine.HtSignStep
import ShrincsGolfCandidate.Match.Machine.SgSave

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

shrincs_block c0 := symRun { noAlias := true } (hsC 0 2) (hsP 0) 60
shrincs_block c0b := symRun { noAlias := true } (hsC 2 14) (hsP 2) 60
shrincs_block c20 := symRun {} (hsC 231 2) (hsP 231) 60
shrincs_block c21 := symRun {} CODE_restore SG_PC_restore 60

theorem spk (F k : Nat) : BitVec.ofNat 64 (F + 224) + BitVec.ofNat 64 (18446744073709551392 + k) = BitVec.ofNat 64 (F + k) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_add (n := 64) 18446744073709551392 k, BitVec.ofNat_add (n := 64) F k, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 224),
    show BitVec.ofNat 64 224 + BitVec.ofNat 64 18446744073709551392 = 0#64 by decide, BitVec.zero_add]

theorem entry_run {s : MachineState} {F : Nat} (hpc : s.pc = SG_PC_ht_sign) (hF8 : F % 8 = 0) (hF : F + 224 ≤ 2 ^ 24) (h2 : s.getReg .x2 = BitVec.ofNat 64 (F + 224))
    {d : Nat} (hd : d ≤ 6) (hu : s.getMem (BitVec.ofNat 64 0x1118) = BitVec.ofNat 64 d) (hF0 : 0x200000 ≤ F) :
    ∃ t, Steps signImage s 30 30 t ∧ t.pc = hsP 16 ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧ t.getReg .x20 = BitVec.ofNat 64 0 ∧ Sv s t F ∧ PT t F d ∧
      RegsPreserved [.x2, .x5, .x6, .x20, .x29] s t ∧ MemEqOutside [(F, F + 168)] s t := by
  have hMB : MEMORY_BYTES = 0x1000000 := rfl
  have hi64 : F + 168 < 2 ^ 64 := by omega
  -- the frame and `jal t4, sg_save`
  have s1 := hs_stepsA 0 2 c0 (by decide) s (hpc.trans (by decide)) trivial
  have e0 := spk F 0
  simp only [Nat.reduceAdd, Nat.add_zero] at e0
  have u2 : (c0.res.toState s).getReg .x2 = BitVec.ofNat 64 F := by simp only [Result.toState_getReg, c0.res, RegFile.get, E.eval, BinOp.eval, h2, e0]
  have u29 : (c0.res.toState s).getReg .x29 = hsP 2 := rfl
  have r1 : RegsPreserved [.x2, .x29] s (c0.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (c0.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  -- the saves
  obtain ⟨v, s2, p2, r2, sv2, m2⟩ := sgSave0_run (c0.res.toState s) rfl u2 hF8 (by rw [hMB]; omega)
  have p2' : v.pc = hsP 2 := by rw [p2, u29]; decide
  have v2 : v.getReg .x2 = BitVec.ofNat 64 F := (r2 .x2 (by decide)).trans u2
  have k : ∀ x, x ∉ [Reg.x2, .x29] → v.getReg x = s.getReg x := fun x h => (r2 x (by simp)).trans (r1 x h)
  have hu' : v.getMem 4376#64 = BitVec.ofNat 64 d :=
    (fr m2 (a := 0x1118) (by decide) (by simp only [List.mem_singleton, forall_eq]; omega)).trans ((m1 _).trans hu)
  -- the place of the next path node, `s4 = 0`
  have ac : ∀ k : Nat, k % 8 = 0 → k < 184 → accessValid (BitVec.ofNat 64 (F + k)) 8 = true := fun k h1 h2 => accN0 (by omega) (by omega)
  have q : ∀ i j : Nat, i < 200 → j < 200 → (BitVec.ofNat 64 (F + i) = BitVec.ofNat 64 (F + j) ↔ i = j) := fun i j hi hj =>
    ⟨fun h => by by_contra hne; exact ofNat_ne (by omega) (by omega) (by omega) h, fun h => by rw [h]⟩
  have z : ∀ k : Nat, k < 200 → (4376#64 = BitVec.ofNat 64 (F + k)) = False := fun k hk => eq_false (ofNat_ne (a := 4376) (by decide) (by omega) (by omega))
  have z' : ∀ k : Nat, k < 200 → (BitVec.ofNat 64 (F + k) = 4376#64) = False := fun k hk => eq_false (ofNat_ne (b := 4376) (by omega) (by decide) (by omega))
  have az : accessValid 4376#64 8 = true := by decide
  have s3 := hs_stepsA 2 14 c0b (by decide) v p2' (by
    simp only [Result.obligs, c0b.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, v2, bv_ofNat_add]
    simp [ac, z, z', az])
  have r3 : RegsPreserved [.x5, .x6, .x20] v (c0b.res.toState v) := SymState.regsPreserved rfl v _
  have mfr : MemEqOutside [(F + 104, F + 168)] v (c0b.res.toState v) := memOne (by omega) fun a ha => by
    have kn : ∀ n : Nat, 104 ≤ n → n < 168 → a ≠ BitVec.ofNat 64 (F + n) := fun n h1 h2 => ha _ (by omega) (by omega)
    simp only [Result.toState_getMem, c0b.res, memEval, Addr.eval, E.eval, BinOp.eval, v2, bv_ofNat_add]
    simp [kn]
  have nm : ∀ i < 13, sgR.getD i .x0 ∉ [Reg.x2, .x29] := by decide
  have esv : ∀ i < 13, svR.getD i .x1 = sgR.getD i .x0 := by decide
  refine ⟨_, (s1.trans s2).trans s3, by simp only [Result.toState_pc, c0b.res, E.eval]; decide, v2, rfl, fun i hi => ?_, ?_,
    (r1.trans r2 (c := [.x2, .x5, .x6, .x20, .x29]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide), fun a ha => ?_⟩
  · rw [fr mfr (a := F + 8 * i) (by omega) (by simp only [List.mem_singleton, forall_eq]; omega), sv2 i hi, esv i hi]
    exact r1 _ (nm i hi)
  · rw [PT]
    simp only [Result.toState_getMem, c0b.res, memEval, Addr.eval, E.eval, BinOp.eval, v2, bv_ofNat_add, hu']
    interval_cases d <;> simp [mnodeA]
  · have h0 := ha _ (List.mem_singleton.mpr rfl)
    simp only at h0
    rw [mfr a (by simp only [List.mem_singleton, forall_eq]; omega), m2 a (by simp only [List.mem_singleton, forall_eq]; omega), m1 a]

theorem exit_run {s0 s : MachineState} {F : Nat} (hpc : s.pc = hsP 231) (hF8 : F % 8 = 0) (hF : F + 224 ≤ 2 ^ 24) (h0 : s0.getReg .x2 = BitVec.ofNat 64 (F + 224))
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (hs : Sv s0 s F) (hr : RegsPreserved (.x2 :: allClob) s0 s) :
    ∃ t, Steps signImage s 17 17 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = s.getReg .x10 ∧ RegsPreserved callerClob s0 t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, st, pt, v5, r1, m1⟩ : ∃ t, Steps signImage s 2 2 t ∧ t.pc = SG_PC_restore ∧ t.getReg .x5 = BitVec.ofNat 64 (F + 224) ∧ RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a :=
    ⟨_, hs_steps 231 2 c20 (by decide) s hpc (by simp [Result.obligs, c20.res, Oblig.all]), by simp only [Result.toState_pc, c20.res, E.eval], by evr [c20.res, h2],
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

end TR

theorem entrySpec : EntrySpec := fun _ _ _ hF hpc h2 hd hu => by
  obtain ⟨h1, h3, h4⟩ := hF.num
  exact TR.entry_run hpc hF.f8 (by omega) h2 hd hu (by omega)

theorem exitSpec : ExitSpec := fun _ _ _ hF hpc h0 h2 hs hr => by
  obtain ⟨h1, h3, h4⟩ := hF.num
  exact TR.exit_run hpc hF.f8 (by omega) h0 h2 hs hr

end ShrincsGolfCandidate.S2769.Machine.HtS
