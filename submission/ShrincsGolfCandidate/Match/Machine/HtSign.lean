import ShrincsGolfCandidate.Match.Machine.HtSignStep
import ShrincsGolfCandidate.Match.Machine.HtSignPath
import ShrincsGolfCandidate.Match.Machine.TreeAllAt
import ShrincsGolfCandidate.Match.Machine.TreeLeaf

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
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.SgNatWrap ShrincsGolfCandidate.S2769.Machine.SgFieldHyb ShrincsGolfCandidate.S2769.Machine.SgTreeHyb

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Tools -/

macro "evr" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval, Result.obligs, Result.obligsSafe, Oblig.all, Oblig.allSafe,
    Oblig.holds, Oblig.holdsSafe, bv_ofNat_add, BitVec.add_zero, and_true, $ts,*])

/-- Words written to one range. -/
theorem memOne {s t : MachineState} {lo hi : Nat} (hhi : hi < 2 ^ 64) (h : ∀ a : Word, (∀ n : Nat, lo ≤ n → n < hi → a ≠ BitVec.ofNat 64 n) → t.getMem a = s.getMem a) :
    MemEqOutside [(lo, hi)] s t := fun a ha => h a (by rintro n h1 h2 rfl; have := ha _ List.mem_cons_self; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp only at this; omega)

theorem hs_stepsA (i n : Nat) {r : Result} (h : symRun { noAlias := true } (hsC i n) (hsP i) 60 = some r) (hin : i + n ≤ CODE_ht_sign.length) (s : MachineState)
    (hpc : s.pc = hsP i) (ho : r.obligsSafe s)
    (hcs : symRunConstSafe { noAlias := true } (hsC i n) (hsP i) 60 SymState.init = true := by decide)
    (hcold : coldRangeBool (hsP i) (hsC i n).length = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_cold_sound h (CodeAt.sub codeAt_SG_ht_sign i n hin) s hpc ho hcs hcold

/-! ### Entry and exit -/

shrincs_block c0 := symRun { noAlias := true } (hsC 0 28) (hsP 0) 60
shrincs_block c20 := symRun {} (hsC 243 2) (hsP 243) 60
shrincs_block c21 := symRun {} CODE_restore SG_PC_restore 60

theorem spk (F k : Nat) : BitVec.ofNat 64 (F + 224) + BitVec.ofNat 64 (18446744073709551392 + k) = BitVec.ofNat 64 (F + k) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_add (n := 64) 18446744073709551392 k, BitVec.ofNat_add (n := 64) F k, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 224),
    show BitVec.ofNat 64 224 + BitVec.ofNat 64 18446744073709551392 = 0#64 by decide, BitVec.zero_add]

theorem entry_run {s : MachineState} {F : Nat} {msg : Node × Node} (hpc : s.pc = SG_PC_ht_sign) (hF8 : F % 8 = 0) (hF : F + 224 ≤ 2 ^ 24) (h2 : s.getReg .x2 = BitVec.ofNat 64 (F + 224))
    {d : Nat} (hd : d ≤ 6) (hu : s.getMem (BitVec.ofNat 64 0x1118) = BitVec.ofNat 64 d) (hF0 : VM_HI ≤ F)
    (hL : NodeRegs s .x10 .x11 .x12 msg.1) (hR : NodeRegs s .x13 .x14 .x15 msg.2) :
    ∃ t, ColdSteps s 28 28 t ∧ t.pc = hsP 28 ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧ t.getReg .x20 = BitVec.ofNat 64 0 ∧ Sv s t F ∧ FM t F msg ∧ PT t F d ∧
      RegsPreserved [.x2, .x5, .x6, .x20] s t ∧ MemEqOutside [(F, F + 168)] s t := by
  have hvh : VM_HI = 0xfe0000 := rfl
  have ac : ∀ k : Nat, k % 8 = 0 → k < 184 → safeAccessValid (BitVec.ofNat 64 (F + k)) 8 = true := fun k h1 h2 => accSafe0 (by omega) (by unfold VM_LO VM_HI; omega)
  have ac0 : safeAccessValid (BitVec.ofNat 64 F) 8 = true := ac 0 rfl (by decide)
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
  have az : safeAccessValid 4376#64 8 = true := by decide
  have hu' : s.getMem 4376#64 = BitVec.ofNat 64 d := hu
  have st := hs_stepsA 0 28 c0 (by decide) s (hpc.trans (by decide)) (by
    simp only [Result.obligsSafe, c0.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h2, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19]
    simp [ac, ac0, z, z0, z', z0', az])
  refine ⟨_, st, by simp only [Result.toState_pc, c0.res, E.eval]; decide, ?_, rfl, ?_, ?_, ?_, SymState.regsPreserved rfl s _, memOne hi64 fun a ha => ?_⟩
  · simp only [Result.toState_getReg, c0.res, RegFile.get, E.eval, BinOp.eval, h2, e0]
  · intro i hi
    interval_cases i <;>
      simp only [Result.toState_getMem, c0.res, memEval, Addr.eval, E.eval, BinOp.eval, h2, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19,
        Nat.mul_zero, Nat.add_zero, Nat.reduceMul] <;> simp [q, q0, svR]
  · constructor <;>
      simp only [Result.toState_getMem, c0.res, memEval, Addr.eval, E.eval, BinOp.eval, h2, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19] <;>
      simp [q, hL.1, hL.2.1, hL.2.2, hR.1, hR.2.1, hR.2.2]
  · rw [PT]
    simp only [Result.toState_getMem, c0.res, memEval, Addr.eval, E.eval, BinOp.eval, h2, e0, e19, hu']
    interval_cases d <;> simp [mnodeA]
  · have k : ∀ n : Nat, n < 168 → a ≠ BitVec.ofNat 64 (F + n) := fun n hn => ha _ (Nat.le_add_right _ _) (Nat.add_lt_add_left hn _)
    have k0 : a ≠ BitVec.ofNat 64 F := k 0 (by decide)
    simp only [Result.toState_getMem, c0.res, memEval, Addr.eval, E.eval, BinOp.eval, h2, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19]
    simp [k, k0]

set_option maxHeartbeats 1000000 in
theorem exit_run {s0 s : MachineState} {F : Nat} (hpc : s.pc = hsP 243) (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hF : F + 224 ≤ 2 ^ 24) (h0 : s0.getReg .x2 = BitVec.ofNat 64 (F + 224))
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (hs : Sv s0 s F) (hr : RegsPreserved (.x2 :: allClob) s0 s) :
    ∃ t, ColdSteps s 17 17 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = s.getReg .x10 ∧ RegsPreserved callerClob s0 t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, st, pt, v5, r1, m1⟩ : ∃ t, ColdSteps s 2 2 t ∧ t.pc = SG_PC_restore ∧ t.getReg .x5 = BitVec.ofNat 64 (F + 224) ∧ RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a :=
    ⟨_, hs_steps_cold 243 2 c20 (by decide) s hpc trivial, by simp only [Result.toState_pc, c20.res, E.eval], by evr [c20.res, h2],
      SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  have h2' : t.getReg .x2 = BitVec.ofNat 64 F := (r1 _ (by decide)).trans h2
  have hs' : Sv s0 t F := fun i hi => (m1 _).trans (hs i hi)
  have g := fun i hi => hs' i hi
  have g0 := g 0 (by decide); have g1 := g 1 (by decide); have g2 := g 2 (by decide); have g3 := g 3 (by decide); have g4 := g 4 (by decide); have g5 := g 5 (by decide)
  have g6 := g 6 (by decide); have g7 := g 7 (by decide); have g8 := g 8 (by decide); have g9 := g 9 (by decide); have g10 := g 10 (by decide); have g11 := g 11 (by decide)
  have g12 := g 12 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12
  have su := symRun_cold_sound c21 codeAt_SG_restore t pt (by
    evr [c21.res, h2']
    repeat' first | trivial | exact accSafe0 (by omega) (by unfold VM_LO VM_HI at *; omega) | refine ⟨?_, ?_⟩) (by decide) (by decide)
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

theorem entrySpec : EntrySpec := fun _ _ _ _ hF hpc h2 hd hu hL hR => by
  obtain ⟨h1, h3, h4⟩ := hF.num
  exact TR.entry_run hpc hF.f8 (by omega) h2 hd hu (by unfold VmSafe.VM_HI; omega) hL hR

theorem exitSpec : ExitSpec := fun _ _ _ hF hpc h0 h2 hs hr => by
  obtain ⟨h1, h3, h4⟩ := hF.num
  exact TR.exit_run hpc hF.f8 (by unfold VmSafe.VM_HI; omega) (by omega) h0 h2 hs hr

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
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.SgNatWrap ShrincsGolfCandidate.S2769.Machine.SgFieldHyb ShrincsGolfCandidate.S2769.Machine.SgTreeHyb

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
    ∃ t, ColdSteps s 33 33 t ∧ t.pc = (if l = 3 then hsP 54 else hsP 152) ∧ LR t F l l 0x100000 gd.pos ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨hlf, hsh, _⟩ := pos_nums gd.pos hl
  obtain ⟨t1, s1, p1, v1, v10, v11, v21, v22, v27, r1, m1⟩ := b1_run hl hpc h20 (henv.mt hl) henv.gd
  obtain ⟨t2, s2, v10', v11', p2, r2, m2⟩ := leafPos_spec_cold t1 p1 l _ hl hlf v10 v11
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

theorem coef_run {t : MachineState} {i : Nat} {dst : Word} (hi : i < 1000) (hF : Fr F) (hl : l < 4) (hd : CBuf dst) (h : LR t F l l H gd.pos) (henv : Env t seed t3 gd) (hpc : t.pc = SG_PC_hs_coefs)
    (h1 : t.getReg .x1 = hsP i) (h14 : t.getReg .x14 = dst) :
    HybRun t (coefsM seed l (htTree l gd.pos.nat) (gd.pos.leafAt l / 12)) 211000 (fun u cs c =>
      u.pc = hsP i ∧ RegsPreserved callerClob t u ∧ MemEqOutside (coR F dst.toNat) t u ∧ CoefAt u dst cs ∧ Cost c 211000 13) := by
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hf8 := hF.f8
  have hlfN := (pos_nums gd.pos hl).1
  obtain ⟨t1, s1, p1, v10, v11, v12, v13, r1, m1⟩ := b8_run hpc hl (leaf_lt gd.pos hl) h.x20 h.x21 h.x22 h.x27 (henv.mt hl)
  have x2 : (t1.getReg .x2).toNat = F := by rw [r1 _ (by decide), h.x2, bv_ofNat_toNat_of_lt (by omega)]
  have hcf := coefs_hyb t1 (p1.trans (by decide)) seed l _ _ dst hl (by unfold nGrps; omega) hd (by unfold StackMS MEMORY_BYTES; rw [x2]; omega) (henv.same m1).seed
    v10 v11 v12 v13 ((r1 _ (by decide)).trans h14)
  refine hsrun s1 (hcf.conseq le_rfl ?_) (by unfold COEFS_STEPS_HYB; omega)
  rintro u cs c ⟨⟨pu, ru, mu⟩, hcs, _, hc⟩ _ c0 hc0 hb0
  rw [r1 _ (by decide), h1, ret_hsP hi] at pu
  rw [stk, x2] at mu
  exact ⟨pu, r1.trans ru (by decide) (fun _ h => h), fun a ha => (mu a ha).trans (m1 a), hcs, cost_mono (cost_add (cost_cold (k := 6) (by omega) hb0) hc) (by unfold COEFS_CYC_HYB; omega) (by omega)⟩

/-- Words 65 to 74, with `ht_leaf`. -/
theorem leaf_run {t : MachineState} {co : List Nat} (hF : Fr F) (hl3 : l < 3) (h : LR t F l l H gd.pos) (henv : Env t seed t3 gd) (hpc : t.pc = hsP 65) (hcs : CoefAt t 0x6400#64 co) :
    HybRun t (htLeafM l (htTree l gd.pos.nat) (gd.pos.leafAt l ^^^ 1) co []) 112000 (fun u r c =>
      u.pc = hsP 75 ∧ RegsPreserved callerClob t u ∧ MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (F - 160, F)] t u ∧ NodeRegs u .x10 .x11 .x12 r.1 ∧ InLeaf l r.1 ∧
        Cost c 112000 (htL l * (htW l - 1) + 2 + dblN l)) := by
  have hl : l < 4 := by omega
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hf8 := hF.f8
  have hxN : gd.pos.leafAt l ^^^ 1 < htN l := (sib_ok l (by omega) _ (pos_nums gd.pos hl).1).2.1
  obtain ⟨t1, s1, p1, v1, v10, v11, v12, v13, v14, v15, v16, r1, m1⟩ := b5_run hpc hl (leaf_lt gd.pos hl) h.x20 h.x21 h.x22 h.x27 (henv.mt hl)
  have x2 : (t1.getReg .x2).toNat = F := by rw [r1 _ (by decide), h.x2, bv_ofNat_toNat_of_lt (by omega)]
  have hlf := htLeaf_low_hyb t1 p1 l _ _ co [] 0x6400#64 0 hl3 hxN (Or.inr (Or.inr rfl)) (coef_frame (a := 0x6400) (rs := []) (fun a _ => m1 a) hcs (by decide) (by simp))
    (fun c => by simp; interval_cases l <;> decide) (Or.inl rfl) (by unfold StackMS MEMORY_BYTES; rw [x2]; omega) v10 v11 v12 v13 v14 v15 v16
  refine hsrun s1 (hlf.conseq le_rfl ?_) (by unfold HTLEAF_STEPS_HYB; simp)
  rintro u r c ⟨⟨pu, ru, mu⟩, hn, hr, _, hc⟩ _ c0 hc0 hb0
  rw [v1, ret_hsP (by decide)] at pu
  simp only [if_true, stk, x2] at mu
  exact ⟨pu, r1.trans ru (by decide) (fun _ h => h), fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [mu a (by rng; omega), m1], hn, hr, cost_mono (cost_add (cost_cold (k := 10) (by omega) hb0) hc) (by unfold HTLEAF_CYC_HYB; simp) (by omega)⟩

theorem node_val {nd : Node} (h : InMerkle nd) : (nodeLo0 nd).toNat + (nodeLo1 nd).toNat * 2 ^ 64 = nd.toNat := by
  simp only [nodeLo0, nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  simp only [InMerkle, MERKLE_RADIX, HI_A] at h
  omega

theorem cT_bd (hl : l < 4) : 0 < htCarryT l ∧ htCarryT l < 2 ^ 63 := by interval_cases l <;> decide

/-- Words 75 to 87, with the division. -/
theorem carry_run {t : MachineState} {up : Pre} (hF : Fr F) (hl : l < 4) (h : LR t F l l (topH l) gd.pos) (henv : Env t seed t3 gd) (hpc : t.pc = hsP 75) (hn : NodeRegs t .x10 .x11 .x12 up.nd)
    (hr : InLeaf l up.nd) (hlf : up.lf = gd.pos.leafAt l ^^^ 1) (hco : l < 3 → CoefAt t 0x6400#64 up.coefs) :
    HybRun t (pure ()) 18500 (fun u _ c => c.cycles ≤ 18500 ∧ c.blocks = 0 ∧ u.pc = (if l = 0 then hsP 130 else hsP 88) ∧ Sib u gd.pos F l up ∧ u.getReg .x8 = BitVec.ofNat 64 (auth0Strip l up.nd).2 ∧
      RegsPreserved pClob t u ∧ MemEqOutside [(0x10a0 + 16 * l, 0x10a0 + 16 * l + 16), (F + 168, F + 192)] t u) := by
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  obtain ⟨cT0, cT1⟩ := cT_bd hl
  obtain ⟨t1, s1, p1, n1, r1, m1⟩ := b6_run hpc hF.f8 (by unfold VM_HI; omega) (by omega) h.x2 hn
  have mv : MetaV t1 (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l := (henv.frame m1 (by
    have hR : RO_MS = 0xffe7f0 ∨ True := Or.inr trivial
    rng; unfold Free; simp only; omega)).mt hl
  obtain ⟨t2, s2, p2, v1, v12, r2, m2⟩ := b6a_run p1 hl ((r1 _ (by decide)).trans h.x27) mv
  have hdiv := hyb_divmod_128_64 t2 p2 (nodeLo0 up.nd) (nodeLo1 up.nd) (htCarryT l) cT0 cT1
    (by rw [r2 _ (by decide), r1 _ (by decide), hn.1]) (by rw [r2 _ (by decide), r1 _ (by decide), hn.2.1]) v12
  refine hsrun (s1.trans s2) (HybRun.then_steps_var (M := 8) hdiv ?_) (by decide)
  rintro t3 _ cd ⟨hd_c, hd_b, _, v10, v11, w12, p3, r3, m3⟩ _
  rw [v1, ret_hsP (by decide)] at p3
  rw [node_val hr.inMerkle] at v10 v11 w12
  have R3 : RegsPreserved pClob t t3 := (r1.trans r2 (c := pClob) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)
  obtain ⟨t4, s4, p4, v8, c0, c1, r4, m4⟩ := b7_run p3 hl (h.keep R3).x20
  have R : RegsPreserved pClob t t4 := R3.trans r4 (fun _ h => h) (by decide)
  have m3' : ∀ a, t3.getMem a = t2.getMem a := fun a => m3 a (by simp)
  have M : MemEqOutside [(0x10a0 + 16 * l, 0x10a0 + 16 * l + 16), (F + 168, F + 192)] t t4 := fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m4 a (by rng; omega), m3', m2, m1 a (by rng; omega)]
  have e16 : ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1)) = BitVec.ofNat 64 (0x10a0 + 16 * l) := by
    rw [show ADDR_CARRY = BitVec.ofNat 64 0x1090 from rfl, bv_ofNat_add]; congr 1; omega
  refine ⟨8, 8, t4, le_rfl, s4, fun hk4 hc4 _ hcs4 c0' hc0' hb0' => ⟨by simp only [ExecCost.add, hb0', hd_b, Nat.zero_add]; omega, by simp only [ExecCost.add, hb0', hd_b], p4, ⟨h.keep R, hlf, hr, ?_, fun h3 => coef_frame (a := 0x6400) M (hco h3) (by decide) (by rng; omega), ⟨?_, ?_⟩⟩, ?_, R, M⟩⟩
  · exact node_frame m4 (node_frame (rs := []) (fun a _ => (m3' a).trans (m2 a)) n1 (by omega) (by simp)) (by omega) (by rng; omega)
  · rw [e16, c0, v10]
    apply BitVec.eq_of_toNat_eq; simp [auth0Strip]
  · rw [e16, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, c1, v11]; rfl
  · rw [v8, w12]; rfl
end

theorem sib_spec : SibSpec := by
  intro s seed t3 gd F l hF hl0 hl hpc h2 h20 henv
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hlfN := (pos_nums gd.pos hl).1
  obtain ⟨hsb, hxN, hsx⟩ := sib_ok l hl _ hlfN
  obtain ⟨t1, s1, p1, lr1, r1, m1⟩ := start_run hl hpc h2 h20 henv
  have E1 := henv.same m1
  have idp : ∀ r ∈ pClob, r ∈ allClob := by decide
  unfold sibM sibBl sibR
  by_cases h3 : l = 3
  · subst h3
    rw [if_pos rfl] at p1
    simp only [if_true]
    have hL := E1.top.leaves
    have n1 : NodeAt t1 (BitVec.ofNat 64 (0x50000 + 32 * (lfN 3 (gd.pos.leafAt 3) ^^^ 1))) (t3.nds.getD (gd.pos.leafAt 3 ^^^ 1) 0) := by
      have := hL.mem _ hxN
      rw [← hsx, BitVec.ofNat_add]; exact this
    have n2 : InLeaf 3 (t3.nds.getD (gd.pos.leafAt 3 ^^^ 1) 0) := by
      rw [List.getD_eq_getElem _ _ (by rw [hL.len]; exact hxN)]; exact hL.lt _ (List.getElem_mem _)
    have n3 : lfN 3 (gd.pos.leafAt 3) < 2048 := lt_of_lt_of_le (lfN_lt 3 hl _ hlfN).1 (by decide)
    have ha : (authPath 3 (gd.pos.leafAt 3) t3.nds t3.pair).1.getD 0 0 = t3.nds.getD (gd.pos.leafAt 3 ^^^ 1) 0 := by rw [authPath, hsb]; rfl
    rw [← ha] at n1 n2
    generalize (authPath 3 (gd.pos.leafAt 3) t3.nds t3.pair).1.getD 0 0 = nd at *
    obtain ⟨t2, s2, p2, nr, v25, r2, m2⟩ := b3_run p1 n3 lr1.x23 n1
    have lr2 : LR t2 F 3 3 (topH 3) gd.pos := ⟨(r2 _ (by decide)).trans lr1.x2, (r2 _ (by decide)).trans lr1.x20, (r2 _ (by decide)).trans lr1.x21, (r2 _ (by decide)).trans lr1.x22,
      (r2 _ (by decide)).trans lr1.x23, v25, (r2 _ (by decide)).trans lr1.x27⟩
    have hcar := carry_run (up := ⟨gd.pos.leafAt 3 ^^^ 1, [], nd⟩) hF hl lr2 (E1.same m2) p2 nr n2 rfl (fun h => absurd h (by decide))
    have hcar' := hcar.map fun _ => (⟨gd.pos.leafAt 3 ^^^ 1, [], nd⟩ : Pre)
    rw [map_eq_bind_pure_comp] at hcar'
    rw [← pure_bind () (fun _ => pure (⟨gd.pos.leafAt 3 ^^^ 1, [], nd⟩ : Pre))]
    refine hsrun (s1.trans s2) (hcar'.conseq le_rfl ?_) (by decide)
    rintro u _ c ⟨_, ⟨hc_c, hc_b, p3, sb, v8, r3, m3⟩, rfl⟩ _ c0 hc0 hb0
    refine ⟨p3, sb, v8, fun _ => rfl, (r1.trans r2 (c := allClob) (fun _ h => h) (by decide)).trans r3 (fun _ h => h) idp, fun a ha => ?_,
      ⟨by simp only [ExecCost.add, hb0, hc_b, Nat.zero_add]; omega, by simp only [ExecCost.add, hb0, hc_b]; omega⟩⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m3 a (by rng; omega), m2, m1]
  · have hl3 : l < 3 := by omega
    rw [if_neg h3] at p1
    simp only [if_neg h3]
    have eH : topH l = 0x100000 := if_neg h3
    obtain ⟨ta, sa, pa, rA, ma⟩ := bL_run p1 hl lr1.x20
    rw [if_neg (by omega)] at pa
    obtain ⟨tb, sb, pb, rJ, mb⟩ := bJ_run pa
    obtain ⟨t2, s2, p2, v1, v14, r2', m2'⟩ := b4_run pb
    have r2 : RegsPreserved [.x1, .x14] t1 t2 := fun r hr => (r2' r hr).trans ((rJ r (by simp)).trans (rA r (by simp)))
    have m2 : ∀ a, t2.getMem a = t1.getMem a := fun a => (m2' a).trans ((mb a).trans (ma a))
    have lr2 := lr1.keep (r2.mono (by decide))
    refine hsrun (((s1.trans sa).trans sb).trans s2) (m' := 365000) (sbind (m₂ := 140000) (coef_run (by decide) hF hl (Or.inr (Or.inr rfl)) lr2 (E1.same m2) p2 v1 v14) ?_ (by decide)) (by decide)
    rintro t4 co c4 ⟨p4, r4, m4, hco, k4⟩
    rw [show (0x6400#64 : Word).toNat = 0x6400 from rfl, coR] at m4
    have E4 := (E1.same m2).frame m4 (by rng; unfold Free; simp only; omega)
    have lr4 := lr2.keep (r4.mono (by decide))
    refine sbind (m₂ := 19000) (leaf_run hF hl3 lr4 E4 p4 hco) ?_ (by decide)
    rintro t5 ⟨nd, mid⟩ c5 ⟨p5, r5, m5, n5, q5, k5⟩
    have E5 := E4.frame m5 (by rng; unfold Free; simp only; omega)
    have lr5 := lr4.keep (r5.mono (by decide))
    have hcar := carry_run (up := ⟨gd.pos.leafAt l ^^^ 1, co, nd⟩) hF hl (by rw [eH]; exact lr5) E5 p5 n5 q5 rfl
      (fun _ => coef_frame (a := 0x6400) m5 hco (by decide) (by rng; omega))
    have hcar' := hcar.map fun _ => (⟨gd.pos.leafAt l ^^^ 1, co, nd⟩ : Pre)
    rw [map_eq_bind_pure_comp] at hcar'
    rw [← pure_bind () (fun _ => pure (⟨gd.pos.leafAt l ^^^ 1, co, nd⟩ : Pre))]
    refine hcar'.conseq (by decide) ?_
    rintro u _ c6 ⟨_, ⟨hc6, hb6, p6, sb, v8, r6, m6⟩, rfl⟩ _ c0 hc0 hb0
    have R : RegsPreserved allClob s u := (((r1.trans r2 (c := allClob) (fun _ h => h) (by decide)).trans r4 (c := allClob) (fun _ h => h) (by decide)).trans r5 (c := allClob) (fun _ h => h) (by decide)).trans r6
      (fun _ h => h) idp
    have kc6 : Cost c6 18500 0 := ⟨by rw [hb6]; omega, by omega⟩
    refine ⟨p6, sb, v8, fun h => absurd h h3, R, fun a ha => ?_, cost_mono (cost_add (cost_cold (k := 38) (by omega) hb0) (cost_add k4 (cost_add k5 kc6))) (by omega) (by omega)⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m6 a (by rng; omega), m5 a (by rng; omega), m4 a (by rng; omega), m2, m1]

/-- **Round 0**: the sibling leaf of layer 0 is read from `ADDR_AUTH0`, where `hs_pre0` put it. -/
theorem sib0_spec : Sib0Spec := by
  intro s seed t3 gd F up hF hpc h2 h20 henv hlf hmer hnd hco
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  obtain ⟨t1, s1, p1, lr1, r1, m1⟩ := start_run (l := 0) (by decide) hpc h2 h20 henv
  rw [if_neg (by decide)] at p1
  obtain ⟨ta, sa, pa, ra, ma⟩ := bL_run p1 (by decide) lr1.x20
  rw [if_pos rfl] at pa
  have mA : ∀ a, ta.getMem a = s.getMem a := fun a => (ma a).trans (m1 a)
  obtain ⟨t2, s2, p2, nr, r2, m2⟩ := bA_run (nd := up.nd) pa (node_frame (a := 0x1360) (rs := []) (fun a _ => mA a) hnd (by decide) (by simp))
  have mB : ∀ a, t2.getMem a = s.getMem a := fun a => (m2 a).trans (mA a)
  have rB : RegsPreserved pClob t1 t2 := ra.trans r2 (by decide) (by decide)
  have lr2 : LR t2 F 0 0 (topH 0) gd.pos := lr1.keep rB
  have hcar := carry_run hF (by decide) lr2 (henv.same mB) p2 nr hmer hlf
    (fun _ => coef_frame (a := 0x6400) (rs := []) (fun a _ => mB a) hco (by decide) (by simp))
  refine hsrun ((s1.trans sa).trans s2) (hcar.conseq le_rfl ?_) (by decide)
  rintro u _ c ⟨hc_c, hc_b, p3, sb, v8, r3, m3⟩ _ c0 hc0 hb0
  rw [if_pos rfl] at p3
  refine ⟨by simp only [ExecCost.add, hb0, hc_b]; omega, by simp only [ExecCost.add, hb0, hc_b], p3, sb, v8,
    r1.trans (rB.trans r3 (c := pClob) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (by decide), fun a ha => ?_⟩
  unfold sib0R at ha
  rw [m3 a (by rngat ha; omega), mB]

end ShrincsGolfCandidate.S2769.Machine.HtS

end E1HtSignSib

section E1HtSignCtr

/-! # round 0 of `ht_sign` (2,760): the message call of the accepted pair once more, words 130 to 151 and 202 to 206 -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.SgNatWrap ShrincsGolfCandidate.S2769.Machine.SgFieldHyb ShrincsGolfCandidate.S2769.Machine.SgTreeHyb

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block c1 := symRun {} (hsC 130 19) (hsP 130) 60
shrincs_block c2 := symRun {} (hsC 150 2) (hsP 150) 60
shrincs_block b9 := symRun {} (hsC 202 5) (hsP 202) 60

/-- Words 130 to 148: the input of the message call of layer 0, counter 0. The program leaves out the high bits of the pair, which are 0. -/
theorem c1_run {s : MachineState} {tree lf F : Nat} {msg : Node × Node} (hpc : s.pc = hsP 130) (hlf : lf < 1024) (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hF : F + 224 ≤ 2 ^ 24)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree) (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (hm : FM s F msg)
    (ka : InMerkle msg.1) (kb : InMerkle msg.2) :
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
  · ev [c1.res, h2]
    exact ⟨accSafe0 (by omega) (by unfold VM_LO VM_HI at *; omega), accSafe0 (by omega) (by unfold VM_LO VM_HI at *; omega), accSafe0 (by omega) (by unfold VM_LO VM_HI at *; omega), accSafe0 (by omega) (by unfold VM_LO VM_HI at *; omega)⟩
  · rw [ew]
    interval_cases j <;> ev [c1.res, h2, h21, h22, sh4, hm.a0, hm.a1, hm.b0, hm.b1] <;> first | exact eo | simp
  · have k : ∀ n : Nat, 0x1000 ≤ n → n < 0x1040 → x ≠ BitVec.ofNat 64 n := hx
    ev [c1.res, h2, h21, h22]
    simp [k]

theorem b9_run {s : MachineState} (hpc : s.pc = hsP 202) (h20 : s.getReg .x20 = BitVec.ofNat 64 0) :
    ∃ t, ColdSteps s 5 5 t ∧ t.pc = hsP 207 ∧ t.getMem (BitVec.ofNat 64 0x1070) = s.getReg .x18 ∧ RegsPreserved [.x5, .x6] s t ∧ MemEqOutside [(0x1070, 0x1078)] s t := by
  have e4 := shlN (a := 0) (k := 3) (by decide) (by decide)
  refine ⟨_, hs_steps_cold 202 5 b9 (by decide) s hpc ?_, by simp only [Result.toState_pc, b9.res, E.eval]; decide, ?_, SymState.regsPreserved rfl s _, memOne (by decide) fun a ha => ?_⟩
  all_goals ev [b9.res, h20, sh3, e4, Nat.zero_mul, Nat.zero_add]
  · exact accSafe0 (by decide) (by unfold VM_LO VM_HI; decide)
  · exact if_pos trivial
  · rw [if_neg (ha _ (by decide) (by decide))]

/-- **Round 0**: the call, then the counter 0 to `ADDR_CTRS`. -/
theorem ag0_spec : Ag0Spec := by
  intro s gd msg F up ds hF hpc hfm ka kb sb hwd hlt
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hf8 := hF.f8
  have hlf := leaf_lt gd.pos (l := 0) (by decide)
  obtain ⟨u, s1, p1, v5, v10, v11, v12, hw, r1, m1⟩ := c1_run hpc hlf hf8 (by unfold VM_HI; omega) (by omega) sb.lr.x2 sb.lr.x21 sb.lr.x22 hfm ka kb
  have hf : fetch signImage u = some (.base .ECALL) := by rw [CodeAt.fetch_at codeAt_SG_ht_sign 149 0x00000073#32 rfl u p1, decode_ecall]
  have hva : hashArgumentsValid u = true := hashArgumentsValid_of u _ _ 1 v10 v11 v12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = wireHWots 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) 0 msg.1 msg.2 := by
    unfold wireHWots
    exact hashInput_eq_mkQuery u _ 1 le_rfl _ v10 v11 (by decide) (by decide) hw
  have hsafe : SafeHash u := ⟨Or.inl (by rw [v10, v11]; decide), Or.inl (by rw [v12]; decide)⟩
  have hcold_ec : ColdPC u.pc := p1 ▸ (by simpa using coldRangeBool_spec (pc := hsP 149) (n := 1) (by decide) 0 (by decide))
  have q := ((HybRun.of_hash hf v5 hva hsafe hcold_ec hq).map fun _ => ())
  rw [map_eq_bind_pure_comp] at q
  unfold againS0
  refine hsrun (m' := 26 + 25 * 7) s1 ?_ (by decide)
  refine (q.then_steps_var (M := 7) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro _ _ c1 ⟨ans, ⟨rfl, _, hc1c, hc1b, _⟩, rfl⟩ _
  have hwo : MemEqOutside [(0x1040, 0x1060)] u (writeHash u ans) := fun x hx => by
    have hx := hx (0x1040, 0x1060) (List.mem_cons_self ..)
    apply writeHash_getMem_ne <;> rw [v12] <;> rintro rfl <;> revert hx <;> decide
  have hzp : (writeHash u ans).pc = hsP 150 := by rw [writeHash_pc, p1]; decide
  have hzr : ∀ r, (writeHash u ans).getReg r = u.getReg r := writeHash_getReg u ans
  generalize writeHash u ans = z at *
  have s2 : ColdSteps z 2 2 (c2.res.toState z) := hs_steps_cold 150 2 c2 (by decide) z hzp trivial
  have p2 : (c2.res.toState z).pc = hsP 202 := by simp only [Result.toState_pc, c2.res, E.eval]; decide
  have v18 : (c2.res.toState z).getReg .x18 = 0#64 := rfl
  have r2 : RegsPreserved [.x18] z (c2.res.toState z) := SymState.regsPreserved rfl z _
  have m2 : ∀ x, (c2.res.toState z).getMem x = z.getMem x := SymState.memEq_of_nil rfl z _
  generalize c2.res.toState z = w at *
  have rz : RegsPreserved [] u z := fun r _ => hzr r
  have R1 : RegsPreserved pClob s w := (r1.trans rz (c := pClob) (by decide) (by decide)).trans r2 (fun _ h => h) (by decide)
  obtain ⟨t, s3, p3, c3, r3, m3⟩ := b9_run p2 (sb.lr.keep R1).x20
  have R : RegsPreserved pClob s t := R1.trans r3 (fun _ h => h) (by decide)
  have M : MemEqOutside ag0R s t := fun x hx => by
    unfold ag0R at hx; rngat hx
    rw [m3 x (by rng; omega), m2, hwo x (by rng; omega), m1 x (by rng; omega)]
  refine ⟨7, 7, t, le_rfl, s2.trans s3, fun hk2 hc2 _ hcs2 c0 hc0 hb0 => ⟨p3, sb.lr.keep R, ⟨?_, ?_, hlt⟩, R.mono (by decide), M, ?_⟩⟩
  · rw [ctr_addr, show 0x1070 + 8 * 0 = 0x1070 from rfl, c3, v18]
  · exact wdigs_frame M hwd (by decide) (by unfold ag0R; rng; omega)
  · have hbl : (wireHWots 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) 0 msg.1 msg.2).blocks = 1 := mkQuery_blocks _ _ _
    simp only [Cost, ExecCost.add, hb0, hc1b, hbl, Nat.zero_add, Nat.add_zero] at *
    omega

end ShrincsGolfCandidate.S2769.Machine.HtS

end E1HtSignCtr

section E1HtSignKeep

/-! # `hs_keep`: the layer whose word is known waits for its tree -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.SgNatWrap ShrincsGolfCandidate.S2769.Machine.SgFieldHyb ShrincsGolfCandidate.S2769.Machine.SgTreeHyb

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block k0 := symRun { noAlias := true } (hsC 207 10) (hsP 207) 60
shrincs_block k1 := symRun {} (hsC 217 4) (hsP 217) 60
shrincs_block k2 := symRun {} (hsC 221 3) (hsP 221) 60
shrincs_block k3 := symRun {} (hsC 224 4) (hsP 224) 60
shrincs_block k4 := symRun {} (hsC 228 3) (hsP 228) 60

theorem k0_run {s : MachineState} {F : Nat} {nd : Node} (hpc : s.pc = hsP 207) (hF : Fr F) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (hn : NodeAt s (BitVec.ofNat 64 (F + 168)) nd) :
    ∃ t, ColdSteps s 10 10 t ∧ t.pc = hsP 217 ∧ NodeAt t ADDR_AUTH0 nd ∧ t.getReg .x5 = BitVec.ofNat 64 (0x6000 + 8 * 0) ∧ t.getReg .x6 = BitVec.ofNat 64 0x6320 ∧
      RegsPreserved [.x5, .x6] s t ∧ MemEqOutside [(0x1360, 0x1378)] s t := by
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hf8 := hF.f8
  obtain ⟨n0, n1, n2⟩ := hn
  simp only [bv_ofNat_add, Nat.add_assoc, Nat.reduceAdd] at n0 n1 n2
  have q : ∀ i j : Nat, i < 2 ^ 21 → j < 200 → BitVec.ofNat 64 i ≠ BitVec.ofNat 64 (F + j) := fun i j hi hj => ofNat_ne (by omega) (by omega) (by omega)
  refine ⟨_, hs_steps_cold' 207 10 k0 (by decide) s hpc ?_, by simp only [Result.toState_pc, k0.res, E.eval]; decide, ⟨?_, ?_, ?_⟩, rfl, rfl,
    SymState.regsPreserved rfl s _, memOne (by decide) fun a ha => ?_⟩
  · ev [k0.res, h2]
    repeat' first | exact (q _ _ (by decide) (by decide)) | exact (q _ _ (by decide) (by decide)).symm | exact accSafe0 (by omega) (by unfold VM_LO VM_HI at *; omega) | (unfold safeAccessValid accessValid safeWordBool MEMORY_BYTES VM_LO VM_HI; decide) | refine ⟨?_, ?_⟩
  · ev [k0.res, h2, n0, n1, n2]; first | rfl | simp [ADDR_AUTH0]
  · ev [k0.res, h2, n0, n1, n2]; first | rfl | simp [ADDR_AUTH0]
  · ev [k0.res, h2, n0, n1, n2]; first | rfl | simp [ADDR_AUTH0]
  · exact ((if_neg (ha 4976 (by decide) (by decide))).trans ((if_neg (ha 4968 (by decide) (by decide))).trans (if_neg (ha 4960 (by decide) (by decide)))))

theorem k1_run {s : MachineState} {i : Nat} (hpc : s.pc = hsP 217) (hi : i < 100) (h5 : s.getReg .x5 = BitVec.ofNat 64 (0x6000 + 8 * i)) (h6 : s.getReg .x6 = BitVec.ofNat 64 0x6320) :
    ∃ t, ColdSteps s 4 4 t ∧ t.pc = (if i + 1 < 100 then hsP 217 else hsP 221) ∧ t.getReg .x5 = BitVec.ofNat 64 (0x6000 + 8 * (i + 1)) ∧
      t.getMem (BitVec.ofNat 64 (0x6000 + 8 * i)) = s.getMem (BitVec.ofNat 64 (0x6400 + 8 * i)) ∧ RegsPreserved [.x5, .x7] s t ∧ MemEqOutside [(0x6000 + 8 * i, 0x6000 + 8 * i + 8)] s t := by
  have a1 : 0x6000 + 8 * i + 1024 = 0x6400 + 8 * i := by omega
  refine ⟨_, hs_steps_cold 217 4 k1 (by decide) s hpc ?_, ?_, ?_, ?_, SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [k1.res, h5, h6, a1]
  · exact ⟨accSafe0 (by omega) (by unfold VM_LO VM_HI at *; omega), accSafe0 (by omega) (by unfold VM_LO VM_HI at *; omega)⟩
  · rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    simp only [decide_eq_true_eq]
    by_cases h : i + 1 < 100
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  · rw [show 0x6000 + 8 * i + 8 = 0x6000 + 8 * (i + 1) by omega]
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega))]

theorem copyC_run : ∀ (r i : Nat) (s : MachineState), i + (r + 1) = 100 → s.pc = hsP 217 → s.getReg .x5 = BitVec.ofNat 64 (0x6000 + 8 * i) → s.getReg .x6 = BitVec.ofNat 64 0x6320 →
    ∃ t, ColdSteps s (4 * (r + 1)) (4 * (r + 1)) t ∧ t.pc = hsP 221 ∧ t.getReg .x5 = BitVec.ofNat 64 0x6320 ∧
      (∀ j, i ≤ j → j < 100 → t.getMem (BitVec.ofNat 64 (0x6000 + 8 * j)) = s.getMem (BitVec.ofNat 64 (0x6400 + 8 * j))) ∧ RegsPreserved [.x5, .x7] s t ∧
      MemEqOutside [(0x6000 + 8 * i, 0x6320)] s t := by
  intro r
  induction r with
  | zero =>
    intro i s hi hpc h5 h6
    obtain rfl : i = 99 := by omega
    obtain ⟨t, st, p, v5, w, r1, m1⟩ := k1_run hpc (by decide) h5 h6
    exact ⟨t, st, p, v5, fun j h1 h2 => by obtain rfl : j = 99 := by omega
                                           exact w, r1, m1⟩
  | succ r ih =>
    intro i s hi hpc h5 h6
    obtain ⟨t, st, p, v5, w, r1, m1⟩ := k1_run hpc (by omega) h5 h6
    rw [if_pos (by omega)] at p
    obtain ⟨u, su, pu, v5', w', r2, m2⟩ := ih (i + 1) t (by omega) p v5 ((r1 _ (by decide)).trans h6)
    refine ⟨u, (st.trans su).of_eq (by ring) (by ring), pu, v5', fun j h1 h2 => ?_, r1.trans r2 (fun _ h => h) (fun _ h => h), fun a ha => ?_⟩
    · rcases Nat.eq_or_lt_of_le h1 with rfl | h
      · rw [fr m2 (by omega) (by rng; omega), w]
      · rw [w' j h h2, fr m1 (by omega) (by rng; omega)]
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [m2 a (by rng; omega), m1 a (by rng; omega)]

/-- The pointer to the last coefficient moves with them. -/
theorem k2_run {s : MachineState} (hpc : s.pc = hsP 221) (h5 : s.getReg .x5 = BitVec.ofNat 64 0x6320) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = hsP 224 ∧ t.getMem (BitVec.ofNat 64 0x6320) = s.getMem (BitVec.ofNat 64 0x6720) + 18446744073709550592#64 ∧
      RegsPreserved [.x7] s t ∧ MemEqOutside [(0x6320, 0x6328)] s t := by
  refine ⟨_, hs_steps_cold 221 3 k2 (by decide) s hpc ?_, by simp only [Result.toState_pc, k2.res, E.eval]; decide, ?_, SymState.regsPreserved rfl s _, memOne (by decide) fun a ha => ?_⟩
  all_goals ev [k2.res, h5, Nat.reduceAdd]
  · exact ⟨accSafe0 (by decide) (by unfold VM_LO VM_HI; decide), accSafe0 (by decide) (by unfold VM_LO VM_HI; decide)⟩
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega))]

theorem k3_run {s : MachineState} {F : Nat} (hpc : s.pc = hsP 224) (hF : Fr F) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) :
    ∃ t, ColdSteps s 4 4 t ∧ t.pc = hsP 228 ∧ t.getMem (BitVec.ofNat 64 (F + 192)) = s.getReg .x21 ∧ t.getMem (BitVec.ofNat 64 (F + 200)) = s.getReg .x22 ∧
      t.getMem (BitVec.ofNat 64 (F + 208)) = s.getReg .x23 ∧ t.getMem (BitVec.ofNat 64 (F + 216)) = s.getReg .x27 ∧ RegsPreserved [] s t ∧ MemEqOutside [(F + 192, F + 224)] s t := by
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hf8 := hF.f8
  have q : ∀ i j : Nat, i < 224 → j < 224 → i ≠ j → BitVec.ofNat 64 (F + i) ≠ BitVec.ofNat 64 (F + j) := fun i j hi hj h => ofNat_ne (by omega) (by omega) (by omega)
  refine ⟨_, hs_steps_cold 224 4 k3 (by decide) s hpc ?_, by simp only [Result.toState_pc, k3.res, E.eval]; decide, ?_, ?_, ?_, ?_, SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [k3.res, h2]
  · exact ⟨accSafe0 (by omega) (by unfold VM_LO VM_HI at *; omega), accSafe0 (by omega) (by unfold VM_LO VM_HI at *; omega), accSafe0 (by omega) (by unfold VM_LO VM_HI at *; omega), accSafe0 (by omega) (by unfold VM_LO VM_HI at *; omega)⟩
  · simp [q]
  · simp [q]
  · simp [q]
  · simp
  · rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]

theorem k4_run {s : MachineState} {l : Nat} (hpc : s.pc = hsP 228) (hl : l < 4) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = (if l < 3 then hsP 28 else hsP 231) ∧ t.getReg .x20 = BitVec.ofNat 64 (l + 1) ∧ RegsPreserved [.x5, .x20] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, hs_steps_cold 228 3 k4 (by decide) s hpc trivial, ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  all_goals ev [k4.res, h20]
  interval_cases l <;> decide

/-- Coefficients at `0x6000` after the copy. -/
theorem coef_copy {s t : MachineState} {cs : List Nat} (h : CoefAt s 0x6400#64 cs) (hm : ∀ j < 100, t.getMem (BitVec.ofNat 64 (0x6000 + 8 * j)) = s.getMem (BitVec.ofNat 64 (0x6400 + 8 * j)))
    (hl : t.getMem (BitVec.ofNat 64 0x6320) = s.getMem (BitVec.ofNat 64 0x6720) + 18446744073709550592#64) : CoefAt t coefBufB cs := by
  have h9 := h.len
  refine ⟨h.pos, h.len, h.lt, fun i hi => ?_, ?_⟩
  · obtain ⟨a, b, c⟩ := h.mem i hi
    have e : (0x6400#64 : Word) = BitVec.ofNat 64 0x6400 := rfl
    have e' : (coefBufB : Word) = BitVec.ofNat 64 0x6000 := rfl
    have e8 : (8#64 : Word) = BitVec.ofNat 64 8 := rfl
    have e16 : (16#64 : Word) = BitVec.ofNat 64 16 := rfl
    rw [e, bv_ofNat_add] at a b c
    rw [e8, bv_ofNat_add] at b
    rw [e16, bv_ofNat_add] at c
    have k0 := hm (4 * i) (by omega); have k1 := hm (4 * i + 1) (by omega); have k2 := hm (4 * i + 2) (by omega)
    rw [show 0x6000 + 8 * (4 * i) = 0x6000 + 32 * i by omega, show 0x6400 + 8 * (4 * i) = 0x6400 + 32 * i by omega] at k0
    rw [show 0x6000 + 8 * (4 * i + 1) = 0x6000 + 32 * i + 8 by omega, show 0x6400 + 8 * (4 * i + 1) = 0x6400 + 32 * i + 8 by omega] at k1
    rw [show 0x6000 + 8 * (4 * i + 2) = 0x6000 + 32 * i + 16 by omega, show 0x6400 + 8 * (4 * i + 2) = 0x6400 + 32 * i + 16 by omega] at k2
    rw [e', bv_ofNat_add]
    exact ⟨k0.trans a, by rw [e8, bv_ofNat_add]; exact k1.trans b, by rw [e16, bv_ofNat_add]; exact k2.trans c⟩
  · have := h.last
    change s.getMem (BitVec.ofNat 64 0x6720) = _ at this
    change t.getMem (BitVec.ofNat 64 0x6320) = _
    rw [hl, this, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 _), BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (32 * (cs.length - 1)))]; rfl

theorem keep_run : KeepSpec := by
  intro s p F l ctr up ds hF hl hpc hs hg hpt
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hL : htL l ≤ 22 := by interval_cases l <;> decide
  obtain ⟨t0, s0, p0, n0, v5, v6, r0, m0⟩ := k0_run hpc hF hs.lr.x2 hs.nd
  obtain ⟨t1, s1, p1, w5, c1, r1, m1⟩ := copyC_run 99 0 t0 (by decide) p0 v5 v6
  obtain ⟨t2, s2, p2, c2, r2, m2⟩ := k2_run p1 w5
  have R2 : RegsPreserved [.x5, .x6, .x7] s t2 := (r0.trans r1 (c := [.x5, .x6, .x7]) (by decide) (by decide)).trans r2 (by decide) (by decide)
  obtain ⟨t3, s3, p3, f0, f1, f2, f3, r3, m3⟩ := k3_run p2 hF ((R2 _ (by decide)).trans hs.lr.x2)
  have R3 : RegsPreserved [.x5, .x6, .x7] s t3 := R2.trans r3 (by decide) (by decide)
  obtain ⟨t4, s4, p4, v20, r4, m4⟩ := k4_run p3 hl ((R3 _ (by decide)).trans hs.lr.x20)
  have R4 : RegsPreserved [.x5, .x6, .x7, .x20] s t4 := R3.trans r4 (by decide) (by decide)
  have M14 : MemEqOutside [(0x6000, 0x6328), (F + 192, F + 224)] t0 t4 := fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m4, m3 a (by rng; omega), m2 a (by rng; omega), m1 a (by rng; omega)]
  have M : MemEqOutside (keepR F) s t4 := fun a ha => by
    unfold keepR at ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [M14 a (by rng; omega), m0 a (by rng; omega)]
  have M' := M
  unfold keepR at M'
  refine ⟨t4, _, ?_, (((s0.trans s1).trans s2).trans s3).trans s4, p4, ?_, ⟨⟨?_, wdigs_frame M' hg.wd hL (by rng; omega), hg.lt⟩, hs.lf, hs.mer, node_frame (a := 0x1360) M14 n0 (by decide) (by rng; omega),
    fun h3 => ?_, w2_frame hl M' hs.rem (by rng; omega), hpt.frame M' (by omega) (by rng; omega), ?_, ?_, ?_, ?_⟩, R4.mono (by decide), M⟩
  · decide
  · exact ⟨(R4 _ (by decide)).trans hs.lr.x2, v20, (R4 _ (by decide)).trans hs.lr.x21, (R4 _ (by decide)).trans hs.lr.x22, (R4 _ (by decide)).trans hs.lr.x23, (R4 _ (by decide)).trans hs.lr.x25,
      (R4 _ (by decide)).trans hs.lr.x27⟩
  · rw [← hg.ctr, ctr_addr]; exact fr M' (by omega) (by rng; omega)
  · refine coef_copy (coef_frame (a := 0x6400) m0 (hs.co h3) (by decide) (by rng; omega)) (fun j hj => ?_) ?_
    · rw [m4, fr m3 (by omega) (by rng; omega), fr m2 (by omega) (by rng; omega), c1 j (Nat.zero_le _) hj]
    · rw [m4, fr m3 (by omega) (by rng; omega), c2, fr m1 (by omega) (by rng; omega)]
  · rw [m4, f0, R2 _ (by decide), hs.lr.x21]
  · rw [m4, f1, R2 _ (by decide), hs.lr.x22]
  · rw [m4, f2, R2 _ (by decide), hs.lr.x23]
  · rw [m4, f3, R2 _ (by decide), hs.lr.x27]

end ShrincsGolfCandidate.S2769.Machine.HtS

end E1HtSignKeep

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
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.SgNatWrap ShrincsGolfCandidate.S2769.Machine.SgFieldHyb ShrincsGolfCandidate.S2769.Machine.SgTreeHyb

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block d0 := symRun {} (hsC 231 2) (hsP 231) 60
shrincs_block d1 := symRun {} (hsC 235 3) (hsP 235) 60
shrincs_block d2 := symRun {} (hsC 238 4) (hsP 238) 60
shrincs_block d3 := symRun {} (hsC 242 1) (hsP 242) 60

theorem d0_run {s : MachineState} (hpc : s.pc = hsP 231) : ∃ t, ColdSteps s 2 2 t ∧ t.pc = hsP 235 ∧
    t.getReg .x20 = BitVec.ofNat 64 3 ∧ RegsPreserved [.x20] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, hs_steps_cold 231 2 d0 (by decide) s hpc trivial, rfl, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem d1_run {s : MachineState} (hpc : s.pc = hsP 235) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * 3)) (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * 3)) 3) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = SG_PC_ht_open3 ∧ t.getReg .x1 = hsP 238 ∧ t.getReg .x10 = s.getReg .x22 ∧ t.getReg .x11 = BitVec.ofNat 64 (slotA (1 + htChainOff 3)) ∧
      RegsPreserved [.x1, .x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have m3 := mv.chn
  simp only [bv_ofNat_add] at m3
  refine ⟨_, hs_steps_cold 235 3 d1 (by decide) s hpc ?_, by simp only [Result.toState_pc, d1.res, E.eval], rfl, rfl, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · ev [d1.res, h27]; exact accSafe0 (by omega) (by unfold VM_LO VM_HI at *; omega)
  · ev [d1.res, h27, m3]

theorem d2_run {s : MachineState} (hpc : s.pc = hsP 238) : ∃ t, ColdSteps s 4 4 t ∧ t.pc = SG_PC_hs_path ∧ t.getReg .x1 = hsP 242 ∧ t.getReg .x10 = BitVec.ofNat 64 3 ∧
    t.getReg .x11 = s.getReg .x25 ∧ t.getReg .x12 = s.getReg .x23 ∧ RegsPreserved [.x1, .x10, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, hs_steps_cold 238 4 d2 (by decide) s hpc trivial, by simp only [Result.toState_pc, d2.res, E.eval], rfl, rfl, rfl, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem d3_run {s : MachineState} (hpc : s.pc = hsP 242) : ∃ t, ColdSteps s 1 1 t ∧ t.pc = hsP 243 ∧ t.getReg .x10 = -1 ∧ RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, hs_steps_cold 242 1 d3 (by decide) s hpc trivial, by simp only [Result.toState_pc, d3.res, E.eval]; decide, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem digs_lt {l : Nat} {ds : List Nat} (hl : l < 4) (h : WotsOK l ds) (c : Nat) : ds.getD c 0 < htW l := by
  rw [List.getD_eq_getElem?_getD]
  rcases lt_or_ge c ds.length with hc | hc
  · rw [List.getElem?_eq_getElem hc]; exact h.2.1 _ (List.getElem_mem hc)
  · rw [List.getElem?_eq_none hc]; interval_cases l <;> decide

theorem top_spec (hopens : SparseOpenSpec) : SparseTopSpec := by
  intro s seed t3 gd F pre ds hF lo cache hpc henv hr hw hnd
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
    (by unfold StackOK MEMORY_BYTES; rw [x2]; omega) (by rw [x2]; unfold VM_HI; omega) (v10.trans lr1.x22) v11
  refine hsrun (s1.trans s4) (m' := 175000) (sbind (m₂ := 4500) hop ?_ (by decide)) (by decide)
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
  obtain ⟨t7, k, hk, s7, p7, P⟩ := path_run (H := 0x50000) (gp := gd.pos) hF hl4 (by decide) (by decide) (by decide) p6 lr6.x2 w10 (w11.trans lr5.x25) (w12.trans lr5.x23)
    (hw.pt.frame M5 (by omega) (by rng; omega)) (E5.same m6).top.pair
  rw [v1'', ret_hsP (by decide)] at p7
  obtain ⟨t8, s8, p8, z10, r8, m8⟩ := d3_run p7
  have m7 := P.mem
  rw [e37] at m7
  have M7 : MemEqOutside [(0x1a20 + 8 * 3, 0x1a20 + 8 * 3 + 8), (mnodeA (laySlot gd.pos 3), mnodeA 37), (F + 160, F + 168)] t6 t8 := fun a ha => (m8 a).trans (m7 a ha)
  have M8 : MemEqOutside [] t7 t8 := fun a _ => m8 a
  have M : MemEqOutside (topR gd.pos F) s t8 := fun a ha => by
    unfold topR at ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [M7 a (by rng; omega), M5 a (by rng; omega)]
  have M' := M
  unfold topR at M'
  have R : RegsPreserved allClob s t8 := ((((r1.trans r4 (c := allClob) (by decide) (by decide)).trans r5 (c := allClob) (fun _ h => h) (by decide)).trans r6
    (c := allClob) (fun _ h => h) (by decide)).trans P.regs (c := allClob) (fun _ h => h) (by decide)).trans r8 (fun _ h => h) (by decide)
  refine hsrun ((s6.trans s7).trans s8) (m' := 0) (hsdone fun c6 hc6 hb6 c0 hc0 hb0 => ⟨p8, z10, ⟨?_, ?_, ?_, fun c hc => ?_, fun j hj => ?_⟩, R, M,
    cost_mono (cost_add (cost_cold (k := 5) (by omega) hb0) (cost_add k5 (cost_add (cost_cold (k := k + 5) (by omega) hb6) cost_zero))) (by omega) (by omega)⟩) (by omega)
  · rw [← hw.got.ctr, ctr_addr]; exact fr M' (by decide) (by rng; omega)
  · rw [NonceAt, non_addr, m8, P.non, authPath]
  · rw [← hnd]; exact w2_frame hl4 M' hw.rem (by rng; omega)
  · have e : slotA (1 + htChainOff 3 + c) = slotA (1 + htChainOff 3) + 32 * c := by unfold slotA; ring
    exact node_frame M7 (node_frame (rs := []) (fun a _ => m6 a) (hch c hc) (by omega) (by simp)) (by omega) (by rng; omega)
  · have hj' : j < nP gd.pos 3 := hj
    have e : mnodeA (laySlot gd.pos 3 + j) + 32 ≤ mnodeA (pEnd gd.pos 3) := by unfold mnodeA pEnd; omega
    have := node_frame M8 (P.path j hj) (by omega) (by simp)
    rw [authPath]; exact this

end ShrincsGolfCandidate.S2769.Machine.HtS

end E1HtSignTop3

section E1HtSign

/-! # `ht_sign`, from a tree round and checkpoint opening -/

namespace ShrincsGolfCandidate.S2769.Machine

theorem htSign_spec (hT : HtS.TreeRSpec) (hO : HtS.SparseOpenSpec) : SparseHtSignSpec := HtS.sign_of HtS.entrySpec HtS.exitSpec HtS.sib_spec HtS.sib0_spec HtS.ag0_spec hT HtS.keep_run (HtS.top_spec hO)

end ShrincsGolfCandidate.S2769.Machine

end E1HtSign
