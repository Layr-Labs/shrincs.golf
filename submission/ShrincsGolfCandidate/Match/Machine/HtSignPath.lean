import ShrincsGolfCandidate.Match.Machine.HtSignRest

set_option Elab.async false

section E1HtSignBlk

/-! # the straight-line blocks of `ht_sign` up to the sibling leaf (ColdSteps) -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block b1 := symRun {} (hsC 28 17) (hsP 28) 60
shrincs_block b2 := symRun {} (hsC 45 9) (hsP 45) 60
shrincs_block b3 := symRun {} (hsC 54 8) (hsP 54) 60
shrincs_block b4 := symRun {} (hsC 62 3) (hsP 62) 60
shrincs_block b5 := symRun {} (hsC 65 10) (hsP 65) 60
shrincs_block b6 := symRun {} (hsC 75 3) (hsP 75) 60
shrincs_block b6a := symRun {} (hsC 78 2) (hsP 78) 60
shrincs_block b7 := symRun {} (hsC 80 8) (hsP 80) 60
shrincs_block b8 := symRun {} (CODE_hs_coefs.take 6) SG_PC_hs_coefs 60
shrincs_block bL := symRun {} (hsC 152 1) (hsP 152) 60
shrincs_block bJ := symRun {} (hsC 153 1) (hsP 153) 60
shrincs_block bA := symRun {} (hsC 154 5) (hsP 154) 60

/-! ### Tools -/

macro "ev" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval,
    Result.obligs, Result.obligsSafe, Oblig.all, Oblig.allSafe, Oblig.holds, Oblig.holdsSafe, bv_ofNat_add, BitVec.add_zero, and_true, $ts,*])

theorem sh3 : (3#64 : Word).toNat % 64 = 3 := rfl
theorem sh4 : (4#64 : Word).toNat % 64 = 4 := rfl
theorem sh5 : (5#64 : Word).toNat % 64 = 5 := rfl
theorem sh7 : (7#64 : Word).toNat % 64 = 7 := rfl
theorem sh1 : (1#64 : Word).toNat % 64 = 1 := rfl
theorem sh2 : (2#64 : Word).toNat % 64 = 2 := rfl

theorem shlN {a k : Nat} (hk : k < 64) (h : a * 2 ^ k < 2 ^ 64) : BitVec.ofNat 64 a <<< k = BitVec.ofNat 64 (a * 2 ^ k) := bv_shl_ofNat_eq a k hk h

theorem xor1N {n : Nat} (h : n < 2 ^ 16) : BitVec.ofNat 64 n ^^^ 1#64 = BitVec.ofNat 64 (n ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (n := n) (by omega), bv_ofNat_toNat_of_lt (n := n ^^^ 1) (lt_trans (Nat.xor_lt_two_pow h (by decide)) (by decide))]; rfl

theorem xor1_lt {n k : Nat} (h : n < 2 ^ k) (hk : 1 ≤ k) : n ^^^ 1 < 2 ^ k := Nat.xor_lt_two_pow h (Nat.one_lt_two_pow (by omega))

/-- Words written to one range. -/
theorem memOne {s t : MachineState} {lo hi : Nat} (hhi : hi < 2 ^ 64) (h : ∀ a : Word, (∀ n : Nat, lo ≤ n → n < hi → a ≠ BitVec.ofNat 64 n) → t.getMem a = s.getMem a) :
    MemEqOutside [(lo, hi)] s t := fun a ha => h a (by rintro n h1 h2 rfl; have := ha _ List.mem_cons_self; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp only at this; omega)

theorem ne0 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : (BitVec.ofNat 64 a = BitVec.ofNat 64 b) = False := eq_false (ofNat_ne ha hb h)

theorem posNat_lt (p : HTPos) : p.nat < 2 ^ 37 := by
  have h0 := p.lf0.isLt; have h1 := p.lf1.isLt; have h2 := p.lf2.isLt; have h3 := p.lf3.isLt
  simp only [htN] at h0 h1 h2 h3
  unfold HTPos.nat; omega

/-! ### From the start of a layer to its sibling leaf -/

section
variable {l : Nat} (hl : l < 4)
include hl

theorem b1_run {s : MachineState} {gd : GoodDigest} (hpc : s.pc = hsP 28) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) (hgd : DigestInMem s gd) :
    ∃ t, ColdSteps s 17 17 t ∧ t.pc = SG_PC_leaf_pos ∧ t.getReg .x1 = hsP 45 ∧ t.getReg .x10 = BitVec.ofNat 64 (gd.pos.leafAt l) ∧
      t.getReg .x11 = BitVec.ofNat 64 (htDeep l) ∧ t.getReg .x21 = BitVec.ofNat 64 (htTree l gd.pos.nat) ∧ t.getReg .x22 = BitVec.ofNat 64 (gd.pos.leafAt l) ∧
      t.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l) ∧ RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x21, .x22, .x27, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have hvl : VM_LO = 0xfd0000 := rfl
  have hvh : VM_HI = 0xfe0000 := rfl
  have m0 := mv.h; have m2 := mv.off; have m13 := mv.deep
  have g0 := hgd.pos; have g1 := hgd.leaf l hl
  simp only [bv_ofNat_add, hR, ADDR_POS] at m0 m2 m13 g0 g1
  have e7 := shlN (a := l) (k := 7) (by decide) (by omega)
  have e3 := shlN (a := l) (k := 3) (by decide) (by omega)
  have a0 : l * 2 ^ 7 + 16775792 = 16775792 + 128 * l := by omega
  have a2 : l * 2 ^ 7 + 16775808 = 16775792 + 128 * l + 16 := by omega
  have a13 : l * 2 ^ 7 + 16775896 = 16775792 + 128 * l + 104 := by omega
  have a3 : l * 2 ^ 3 + 4328 = 4320 + (8 + 8 * l) := by omega
  refine ⟨_, hs_steps_cold 28 17 b1 (by decide) s hpc ?_, by simp only [Result.toState_pc, b1.res, E.eval], rfl, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  all_goals ev [b1.res, h20, sh7, sh3, e7, e3, a0, a2, a13, a3, m0, m2, m13, g0, g1]
  · simp only [accSf0 (a := 16775792 + 128 * l) (by omega) (by omega) (Or.inr (by omega)),
      accSf0 (a := 16775792 + 128 * l + 16) (by omega) (by omega) (Or.inr (by omega)),
      accSf0 (a := 16775792 + 128 * l + 104) (by omega) (by omega) (Or.inr (by omega)),
      accSf0 (a := 4320 + (8 + 8 * l)) (by omega) (by omega) (Or.inl (by omega)), and_true]
    try decide
  · have hh : htHeight l + htBitOffset l < 64 := by interval_cases l <;> decide
    rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hh, bv_shr_ofNat_eq _ _ (lt_trans (posNat_lt gd.pos) (by decide)), htTree, Nat.add_comm]

theorem b2_run {s : MachineState} {sh ix : Nat} (hpc : s.pc = hsP 45) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l))
    (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) (hsh : sh ≤ 1) (h10 : s.getReg .x10 = BitVec.ofNat 64 ix) (h11 : s.getReg .x11 = BitVec.ofNat 64 sh) :
    ∃ t, ColdSteps s 9 9 t ∧ t.pc = (if l = 3 then hsP 54 else hsP 152) ∧ t.getReg .x23 = BitVec.ofNat 64 (2 ^ (htHeight l - sh) + ix) ∧
      t.getReg .x24 = BitVec.ofNat 64 sh ∧ t.getReg .x25 = 0x100000#64 ∧ RegsPreserved [.x5, .x6, .x23, .x24, .x25] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have hvh : VM_HI = 0xfe0000 := rfl
  have m0 := mv.h
  rw [← h27] at m0
  have hh : 9 ≤ htHeight l ∧ htHeight l ≤ 10 := by interval_cases l <;> decide
  refine ⟨_, hs_steps_cold 45 9 b2 (by decide) s hpc ?_, ?_, ?_, rfl |>.trans h11, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · ev [b2.res, h27]; exact accSf0 (by omega) (by omega) (Or.inr (by omega))
  · ev [b2.res, h20, bne_iff_ne]
    by_cases h : l = 3
    · rw [if_pos h, if_neg (by rw [h]; exact fun h => h rfl)]
    · rw [if_neg h, if_pos (ofNat_ne (by omega) (by decide) h)]
  · ev [b2.res, m0, h10, h11]
    rw [bv_ofNat_sub (by omega) (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), shlN (a := 1) (by omega) (by
      rw [Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)), bv_ofNat_add, Nat.one_mul]
end

/-- Word 152: layer 0 reads its sibling leaf, layers 1 and 2 make it. -/
theorem bL_run {s : MachineState} {l : Nat} (hpc : s.pc = hsP 152) (hl : l < 4) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = (if l = 0 then hsP 154 else hsP 153) ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, hs_steps_cold 152 1 bL (by decide) s hpc (by simp [Result.obligsSafe, bL.res, Oblig.allSafe]), ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  ev [bL.res, h20, beq_iff_eq]
  by_cases h : l = 0
  · subst h; rw [if_pos rfl]; decide
  · rw [if_neg h, if_neg (ofNat_ne (by omega) (by decide) h)]

theorem bJ_run {s : MachineState} (hpc : s.pc = hsP 153) : ∃ t, ColdSteps s 1 1 t ∧ t.pc = hsP 62 ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, hs_steps_cold 153 1 bJ (by decide) s hpc (by simp [Result.obligsSafe, bJ.res, Oblig.allSafe]), by simp only [Result.toState_pc, bJ.res, E.eval]; decide,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

/-- Words 154 to 158: the sibling leaf of layer 0, from `ADDR_AUTH0`. -/
theorem bA_run {s : MachineState} {nd : Node} (hpc : s.pc = hsP 154) (hm : NodeAt s (BitVec.ofNat 64 0x1360) nd) :
    ∃ t, ColdSteps s 5 5 t ∧ t.pc = hsP 75 ∧ NodeRegs t .x10 .x11 .x12 nd ∧ RegsPreserved [.x5, .x10, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨m0, m1, m2⟩ := hm
  simp only [bv_ofNat_add, Nat.reduceAdd] at m0 m1 m2
  refine ⟨_, hs_steps_cold 154 5 bA (by decide) s hpc ?_, by simp only [Result.toState_pc, bA.res, E.eval]; decide, ⟨?_, ?_, ?_⟩, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  all_goals ev [bA.res]
  all_goals first | exact m0 | exact m1 | exact m2 | decide

/-- The path node of height `j` next to heap index `n`. -/
theorem b3_run {s : MachineState} {n : Nat} {nd : Node} (hpc : s.pc = hsP 54) (hn : n < 2048) (h23 : s.getReg .x23 = BitVec.ofNat 64 n)
    (hm : NodeAt s (BitVec.ofNat 64 (0x50000 + 32 * (n ^^^ 1))) nd) :
    ∃ t, ColdSteps s 8 8 t ∧ t.pc = hsP 75 ∧ NodeRegs t .x10 .x11 .x12 nd ∧ t.getReg .x25 = 0x50000#64 ∧
      RegsPreserved [.x5, .x10, .x11, .x12, .x25] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hx : n ^^^ 1 < 2048 := xor1_lt (k := 11) hn (by decide)
  have hvl : VM_LO = 0xfd0000 := rfl
  obtain ⟨m0, m1, m2⟩ := hm
  simp only [bv_ofNat_add] at m1 m2
  have e5 := shlN (a := n ^^^ 1) (k := 5) (by decide) (by omega)
  have a0 : (n ^^^ 1) * 2 ^ 5 + 327680 = 0x50000 + 32 * (n ^^^ 1) := by omega
  have a1 : (n ^^^ 1) * 2 ^ 5 + 327688 = 0x50000 + 32 * (n ^^^ 1) + 8 := by omega
  have a2 : (n ^^^ 1) * 2 ^ 5 + 327696 = 0x50000 + 32 * (n ^^^ 1) + 16 := by omega
  refine ⟨_, hs_steps_cold 54 8 b3 (by decide) s hpc ?_, by simp only [Result.toState_pc, b3.res, E.eval]; decide, ⟨?_, ?_, ?_⟩, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  all_goals ev [b3.res, h23, xor1N (show n < 2 ^ 16 by omega), sh5, e5, a0, a1, a2, m0, m1, m2]
  generalize n ^^^ 1 = y at *
  exact ⟨accSf0 (by omega) (by omega) (Or.inl (by omega)), accSf0 (by omega) (by omega) (Or.inl (by omega)), accSf0 (by omega) (by omega) (Or.inl (by omega))⟩

/-- `jal hs_coefs` from either place, then the jump to `coefs`. -/
theorem b8_run {s : MachineState} {l tree lf : Nat} (hpc : s.pc = SG_PC_hs_coefs) (hl : l < 4) (hlf : lf < 1024) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l)) (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) :
    ∃ t, ColdSteps s 6 9 t ∧ t.pc = SG_PC_mulmod + FIELD_coefs ∧ t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧
      t.getReg .x12 = BitVec.ofNat 64 (lf / 12) ∧ t.getReg .x13 = BitVec.ofNat 64 (htN l) ∧
      RegsPreserved [.x10, .x11, .x12, .x13] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have hvh : VM_HI = 0xfe0000 := rfl
  have hc : CodeAt signImage SG_PC_hs_coefs (CODE_hs_coefs.take 6) := by have := CodeAt.sub codeAt_SG_hs_coefs 0 6 (by decide); simpa using this
  have m1 := mv.n
  simp only [bv_ofNat_add] at m1
  refine ⟨_, symRun_cold_sound b8 hc s hpc ?_, by simp only [Result.toState_pc, b8.res, E.eval]; decide, rfl |>.trans h20, rfl |>.trans h21, ?_, ?_, SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _⟩
  · ev [b8.res, h27]; exact accSf0 (by omega) (by omega) (Or.inr (by omega))
  · ev [b8.res, h22]; exact rv64_divu_ofNat lf 12 (by omega) (by decide) (by decide)
  · ev [b8.res, h27, m1]

theorem b4_run {s : MachineState} (hpc : s.pc = hsP 62) : ∃ t, ColdSteps s 3 3 t ∧ t.pc = SG_PC_hs_coefs ∧ t.getReg .x1 = hsP 65 ∧ t.getReg .x14 = 0x6400#64 ∧
    RegsPreserved [.x1, .x14] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, hs_steps_cold 62 3 b4 (by decide) s hpc (by simp [Result.obligsSafe, b4.res, Oblig.allSafe]), by simp only [Result.toState_pc, b4.res, E.eval], rfl, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem b5_run {s : MachineState} {l tree lf : Nat} (hpc : s.pc = hsP 65) (hl : l < 4) (hlf : lf < 1024) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l)) (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) :
    ∃ t, ColdSteps s 10 10 t ∧ t.pc = SG_PC_ht_leaf ∧ t.getReg .x1 = hsP 75 ∧ t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧
      t.getReg .x12 = BitVec.ofNat 64 (lf ^^^ 1) ∧ t.getReg .x13 = 0#64 ∧ t.getReg .x14 = BitVec.ofNat 64 (htL l) ∧ t.getReg .x15 = BitVec.ofNat 64 (htW l - 1) ∧
      t.getReg .x16 = 0x6400#64 ∧ RegsPreserved [.x1, .x10, .x11, .x12, .x13, .x14, .x15, .x16] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have hvh : VM_HI = 0xfe0000 := rfl
  have m3 := mv.L; have m4 := mv.w
  simp only [bv_ofNat_add] at m3 m4
  obtain ⟨W, hW⟩ : ∃ W, htW l = W + 1 := ⟨htW l - 1, by have := nums hl; omega⟩
  have := nums hl
  refine ⟨_, hs_steps_cold 65 10 b5 (by decide) s hpc ?_, by simp only [Result.toState_pc, b5.res, E.eval], rfl, rfl |>.trans h20, rfl |>.trans h21, ?_, rfl, ?_, ?_, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · ev [b5.res, h27]; exact ⟨accSf0 (by omega) (by omega) (Or.inr (by omega)), accSf0 (by omega) (by omega) (Or.inr (by omega))⟩
  · ev [b5.res, h22]; exact xor1N (by omega)
  · ev [b5.res, h27, m3]
  · simp only [Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, b5.res, h27, bv_ofNat_add 16775792, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl]
    rw [bv_ofNat_add, m4, hW, ofNat_dec (by omega)]; rfl

/-- The sibling leaf goes to the frame. -/
theorem b6_run {s : MachineState} {nd : Node} {F : Nat} (hpc : s.pc = hsP 75) (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hF : F + 224 ≤ 2 ^ 24) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (hn : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = hsP 78 ∧ NodeAt t (BitVec.ofNat 64 (F + 168)) nd ∧ RegsPreserved [] s t ∧ MemEqOutside [(F + 168, F + 192)] s t := by
  have q : ∀ i j : Nat, i < 200 → j < 200 → i ≠ j → BitVec.ofNat 64 (F + i) ≠ BitVec.ofNat 64 (F + j) := fun i j hi hj h => ofNat_ne (by omega) (by omega) (by omega)
  refine ⟨_, hs_steps_cold 75 3 b6 (by decide) s hpc ?_, by simp only [Result.toState_pc, b6.res, E.eval]; decide, ⟨?_, ?_, ?_⟩,
    SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [b6.res, h2, hn.1, hn.2.1, hn.2.2, Nat.add_assoc, Nat.reduceAdd]
  · exact ⟨accSf0 (by omega) (by omega) (Or.inr (by omega)), accSf0 (by omega) (by omega) (Or.inr (by omega)), accSf0 (by omega) (by omega) (Or.inr (by omega))⟩
  · simp [q]
  · simp [q]
  · simp
  · rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]

theorem b6a_run {s : MachineState} {l : Nat} (hpc : s.pc = hsP 78) (hl : l < 4) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l))
    (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = SG_PC_divmod_128_64 ∧ t.getReg .x1 = hsP 80 ∧ t.getReg .x12 = BitVec.ofNat 64 (htCarryT l) ∧
      RegsPreserved [.x1, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have hvh : VM_HI = 0xfe0000 := rfl
  have m3 := mv.T
  simp only [bv_ofNat_add] at m3
  refine ⟨_, hs_steps_cold 78 2 b6a (by decide) s hpc ?_, by simp only [Result.toState_pc, b6a.res, E.eval], rfl, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · ev [b6a.res, h27]; exact accSf0 (by omega) (by omega) (Or.inr (by omega))
  · ev [b6a.res, h27, m3]

/-- Store of the quotient. Round 0 goes to the repeated message call, the others to the tree below. -/
theorem b7_run {s : MachineState} {l : Nat} (hpc : s.pc = hsP 80) (hl : l < 4) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) :
    ∃ t, ColdSteps s 8 8 t ∧ t.pc = (if l = 0 then hsP 130 else hsP 88) ∧ t.getReg .x8 = s.getReg .x12 ∧ t.getMem (BitVec.ofNat 64 (0x10a0 + 16 * l)) = s.getReg .x10 ∧
      t.getMem (BitVec.ofNat 64 (0x10a0 + 16 * l + 8)) = s.getReg .x11 ∧ RegsPreserved [.x5, .x6, .x8] s t ∧ MemEqOutside [(0x10a0 + 16 * l, 0x10a0 + 16 * l + 16)] s t := by
  have hvl : VM_LO = 0xfd0000 := rfl
  have e4 := shlN (a := l) (k := 4) (by decide) (by omega)
  have a0 : l * 2 ^ 4 + 4256 = 0x10a0 + 16 * l := by omega
  have a1 : l * 2 ^ 4 + 4264 = 0x10a0 + 16 * l + 8 := by omega
  refine ⟨_, hs_steps_cold 80 8 b7 (by decide) s hpc ?_, ?_, rfl, ?_, ?_,
    SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [b7.res, h20, sh4, e4, a0, a1, beq_iff_eq]
  · exact ⟨accSf0 (by omega) (by omega) (Or.inl (by omega)), accSf0 (by omega) (by omega) (Or.inl (by omega))⟩
  · by_cases h : l = 0
    · rw [if_pos h, if_pos (by rw [h])]
    · rw [if_neg h, if_neg (ofNat_ne (by omega) (by decide) h)]
  · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]; exact if_pos trivial
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]

end ShrincsGolfCandidate.S2769.Machine.HtS

end E1HtSignBlk

section E1HtSignPath

/-! # `hs_path`: nonce and path of a layer, from the heap of its tree to the signature memory (ColdSteps) -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

abbrev haP (i : Nat) : Word := SG_PC_hs_path + BitVec.ofNat 64 (4 * i)
abbrev haC (i n : Nat) : List (BitVec 32) := (CODE_hs_path.drop i).take n

theorem ha_cold_all : ∀ i < CODE_hs_path.length, ColdPC (haP i) :=
  coldRangeBool_spec (by decide +kernel)

theorem ha_steps_cold (i n : Nat) {r : Result} (h : symRun {} (haC i n) (haP i) 60 = some r) (hin : i + n ≤ CODE_hs_path.length) (s : MachineState)
    (hpc : s.pc = haP i) (ho : r.obligsSafe s)
    (hcs : symRunConstSafe {} (haC i n) (haP i) 60 SymState.init = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_psteps_sound h (CodeAt.sub codeAt_SG_hs_path i n hin)
    (by have hlen : (haC i n).length = n := by simp only [haC, List.length_take, List.length_drop]; omega
        rw [hlen]; exact fun j hj => by rw [haP, BitVec.add_assoc, bv_ofNat_add, show 4 * i + 4 * j = 4 * (i + j) by omega]; exact ha_cold_all (i + j) (by omega))
    s hpc ho hcs

theorem ha_steps_cold' (i n : Nat) {r : Result} (h : symRun { noAlias := true } (haC i n) (haP i) 60 = some r) (hin : i + n ≤ CODE_hs_path.length) (s : MachineState)
    (hpc : s.pc = haP i) (ho : r.obligsSafe s)
    (hcs : symRunConstSafe { noAlias := true } (haC i n) (haP i) 60 SymState.init = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_psteps_sound h (CodeAt.sub codeAt_SG_hs_path i n hin)
    (by have hlen : (haC i n).length = n := by simp only [haC, List.length_take, List.length_drop]; omega
        rw [hlen]; exact fun j hj => by rw [haP, BitVec.add_assoc, bv_ofNat_add, show 4 * i + 4 * j = 4 * (i + j) by omega]; exact ha_cold_all (i + j) (by omega))
    s hpc ho hcs

shrincs_block p0 := symRun { noAlias := true } (haC 0 9) (haP 0) 60
shrincs_block p1 := symRun {} (haC 9 12) (haP 9) 60
shrincs_block p2 := symRun {} (haC 21 2) (haP 21) 60

/-- The nonce, and the place of the first path node. -/
theorem p0_run {s : MachineState} {l n H F D : Nat} {v : Word} (hpc : s.pc = haP 0) (hl : l < 4) (hn : n < 4096) (hH8 : H % 8 = 0) (hH : H ≤ 0x100000) (hF8 : F % 8 = 0)
    (hF : F + 224 ≤ 2 ^ 24) (hFlo : VM_HI ≤ F) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h10 : s.getReg .x10 = BitVec.ofNat 64 l) (h12 : s.getReg .x12 = BitVec.ofNat 64 n)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 H) (hv : s.getMem (BitVec.ofNat 64 (H + 32 * (n / 2) + 24)) = v) (hD : s.getMem (BitVec.ofNat 64 (F + 160)) = BitVec.ofNat 64 D) :
    ∃ t, ColdSteps s 9 9 t ∧ t.pc = haP 9 ∧ t.getReg .x6 = BitVec.ofNat 64 D ∧ t.getReg .x12 = BitVec.ofNat 64 (n / 2) ∧ t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * l)) = v ∧
      RegsPreserved [.x5, .x6, .x7, .x12] s t ∧ MemEqOutside [(0x1a20 + 8 * l, 0x1a20 + 8 * l + 8)] s t := by
  have hvl : VM_LO = 0xfd0000 := rfl
  have hvh : VM_HI = 0xfe0000 := rfl
  have e1 : BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (n / 2) := bv_shr_ofNat_eq n 1 (by omega)
  have e3 := shlN (a := l) (k := 3) (by decide) (by omega)
  have e5 := shlN (a := n / 2) (k := 5) (by decide) (by omega)
  have a0 : n / 2 * 2 ^ 5 + H + 24 = H + 32 * (n / 2) + 24 := by omega
  have a1 : H + n / 2 * 2 ^ 5 + 24 = H + 32 * (n / 2) + 24 := by omega
  have a2 : l * 2 ^ 3 + 6688 = 0x1a20 + 8 * l := by omega
  have a3 : 6688 + l * 2 ^ 3 = 0x1a20 + 8 * l := by omega
  have q : BitVec.ofNat 64 (F + 160) ≠ BitVec.ofNat 64 (0x1a20 + 8 * l) := ofNat_ne (by omega) (by omega) (by omega)
  refine ⟨_, ha_steps_cold' 0 9 p0 (by decide) s hpc ?_, by simp only [Result.toState_pc, p0.res, E.eval]; decide, ?_, ?_, ?_, SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [p0.res, h2, h10, h12, h11, sh1, sh3, sh5, e1, e3, e5, a0, a1, a2, a3, hv, hD]
  · repeat' first | exact q | exact q.symm | exact accSf0 (by omega) (by omega) (Or.inl (by omega)) | exact accSf0 (by omega) (by omega) (Or.inr (by omega)) | refine ⟨?_, ?_⟩
  all_goals first | exact if_pos trivial | rw [if_neg (ha _ (by omega) (by omega))] | simp [q, q.symm]

/-- One path node. The third word of a Merkle node is 0. -/
theorem p1_run {s : MachineState} {n H D : Nat} {nd : Node} (hpc : s.pc = haP 9) (hn : n < 2048) (hH8 : H % 8 = 0) (hH : H ≤ 0x100000) (hD8 : D % 8 = 0) (hD : D + 32 ≤ VM_LO)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 n) (h11 : s.getReg .x11 = BitVec.ofNat 64 H) (h6 : s.getReg .x6 = BitVec.ofNat 64 D) (hm : NodeAt s (BitVec.ofNat 64 (H + 32 * (n ^^^ 1))) nd) (hk : InMerkle nd) :
    ∃ t, ColdSteps s 12 12 t ∧ t.pc = (if n / 2 = 1 then haP 21 else haP 9) ∧ NodeAt t (BitVec.ofNat 64 D) nd ∧ t.getReg .x12 = BitVec.ofNat 64 (n / 2) ∧
      t.getReg .x6 = BitVec.ofNat 64 (D + 32) ∧ RegsPreserved [.x5, .x6, .x7, .x12, .x28] s t ∧ MemEqOutside [(D, D + 24)] s t := by
  have hx : n ^^^ 1 < 2048 := xor1_lt (k := 11) hn (by decide)
  have hvl : VM_LO = 0xfd0000 := rfl
  obtain ⟨m0, m1, _⟩ := hm
  simp only [bv_ofNat_add] at m0 m1
  have e5 := shlN (a := n ^^^ 1) (k := 5) (by decide) (by omega)
  have a1 : (n ^^^ 1) * 2 ^ 5 = 32 * (n ^^^ 1) := by omega
  have e1 : BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (n / 2) := bv_shr_ofNat_eq n 1 (by omega)
  have hs := ha_steps_cold 9 12 p1 (by decide) s hpc (by
    ev [p1.res, h12, h11, h6, xor1N (show n < 2 ^ 16 by omega), sh5, e5, a1]
    generalize n ^^^ 1 = y at *
    exact ⟨accSf0 (by omega) (by omega) (Or.inl (by omega)), accSf0 (by omega) (by omega) (Or.inl (by omega)),
      accSf0 (by omega) (by omega) (Or.inl (by omega)), accSf0 (by omega) (by omega) (Or.inl (by omega)),
      accSf0 (by omega) (by omega) (Or.inl (by omega))⟩)
  refine ⟨_, hs, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [p1.res, h12, h11, h6, xor1N (show n < 2 ^ 16 by omega), sh1, sh5, e5, e1, a1, m0, m1, merkle_hiBit_zero hk, bne_iff_ne]
  · by_cases h : n / 2 = 1
    · rw [if_pos h, if_neg (by rw [h]; exact fun h => h rfl)]
    · rw [if_neg h, if_pos (ofNat_ne (by omega) (by decide) h)]
  · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega))]; exact if_pos trivial
  · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]; exact if_pos trivial
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]

/-- The place of the next path node, and the return. -/
theorem p2_run {s : MachineState} {F : Nat} (hpc : s.pc = haP 21) (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hF : F + 224 ≤ 2 ^ 24) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getMem (BitVec.ofNat 64 (F + 160)) = s.getReg .x6 ∧ RegsPreserved [] s t ∧ MemEqOutside [(F + 160, F + 168)] s t := by
  refine ⟨_, ha_steps_cold 21 2 p2 (by decide) s hpc ?_, ?_, ?_, SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [p2.res, h2]
  · exact accSf0 (by omega) (by omega) (Or.inr (by omega))
  · first | rfl | simp
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega))]

/-! ### The copy of the path -/

theorem copy_run {H e N : Nat} {o : List Node} (hH8 : H % 8 = 0) (hHlo : 0x50000 ≤ H) (hH : H ≤ 0x100000) (he : e < 2048) (hN : e / 2 ^ N = 1) (hk : ∀ x ∈ o, InMerkle x) (hlen : o.length = N) :
    ∀ (r j D : Nat) (s : MachineState), j + (r + 1) = N → D % 8 = 0 → D + 32 * (r + 1) ≤ 0x4000 → s.pc = haP 9 →
      (∀ i < N, NodeAt s (BitVec.ofNat 64 (H + 32 * (e / 2 ^ i ^^^ 1))) (o.getD i 0)) → s.getReg .x12 = BitVec.ofNat 64 (e / 2 ^ j) → s.getReg .x11 = BitVec.ofNat 64 H →
      s.getReg .x6 = BitVec.ofNat 64 D →
    ∃ t, ColdSteps s (12 * (r + 1)) (12 * (r + 1)) t ∧ t.pc = haP 21 ∧ (∀ i < r + 1, NodeAt t (BitVec.ofNat 64 (D + 32 * i)) (o.getD (j + i) 0)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (D + 32 * (r + 1)) ∧ RegsPreserved [.x5, .x6, .x7, .x12, .x28] s t ∧ MemEqOutside [(D, D + 32 * (r + 1))] s t := by
  have hvl : VM_LO = 0xfd0000 := rfl
  have hmk : ∀ i < N, InMerkle (o.getD i 0) := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hk _ (List.getElem_mem _)
  have hle : ∀ j, e / 2 ^ j < 2048 := fun j => (Nat.div_le_self _ _).trans_lt he
  intro r
  induction r with
  | zero =>
    intro j D s hj hD8 hD hpc hn h12 h11 h6
    obtain ⟨t, st, p, nd, _, v6, r1, m1⟩ := p1_run hpc (hle j) hH8 hH hD8 (by omega) h12 h11 h6 (hn j (by omega)) (hmk j (by omega))
    rw [Nat.div_div_eq_div_mul, ← pow_succ, show j + 1 = N by omega, if_pos hN] at p
    refine ⟨t, st, p, fun i hi => ?_, v6, r1, m1.mono fun a ha => by rngat ha; omega⟩
    obtain rfl : i = 0 := by omega
    exact nd
  | succ r ih =>
    intro j D s hj hD8 hD hpc hn h12 h11 h6
    obtain ⟨t, st, p, nd, v12, v6, r1, m1⟩ := p1_run hpc (hle j) hH8 hH hD8 (by omega) h12 h11 h6 (hn j (by omega)) (hmk j (by omega))
    rw [Nat.div_div_eq_div_mul, ← pow_succ] at p v12
    have h3 : e / 2 ^ (j + 1) ≠ 1 := fun h => by
      have h4 : e / 2 ^ N = e / 2 ^ (j + 1) / 2 ^ (r + 1) := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
      rw [h, hN, Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))] at h4; omega
    rw [if_neg h3] at p
    obtain ⟨t', st', p', nd', v6', r2, m2⟩ := ih (j + 1) (D + 32) t (by omega) (by omega) (by omega) p
      (fun i hi => node_frame m1 (hn i hi) (by have := xor1_lt (k := 11) (hle i) (by decide); omega) (by rng; omega)) v12 ((r1 _ (by decide)).trans h11) v6
    refine ⟨t', (st.trans st').of_eq (by ring) (by ring), p', fun i hi => ?_, by rw [v6']; congr 1; ring, r1.trans r2 (fun _ h => h) (fun _ h => h), fun a ha => ?_⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact node_frame m2 nd (by omega) (by rng; omega)
      · have := nd' (i - 1) (by omega)
        rwa [show D + 32 + 32 * (i - 1) = D + 32 * i by omega, show j + 1 + (i - 1) = j + i by omega] at this
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [m2 a (by rng; omega), m1 a (by rng; omega)]

/-- The path and the nonce of a layer in the signature memory, and the place of the next path node. -/
structure PathPost (p : HTPos) (l F : Nat) (o : List Node × Nat) (s t : MachineState) : Prop where
  path : ∀ j < nP p l, NodeAt t (BitVec.ofNat 64 (mnodeA (laySlot p l + j))) (o.1.getD j 0)
  non : t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * l)) = BitVec.ofNat 64 o.2
  pt : PT t F (pEnd p l)
  regs : RegsPreserved [.x5, .x6, .x7, .x12, .x28] s t
  mem : MemEqOutside [(0x1a20 + 8 * l, 0x1a20 + 8 * l + 8), (mnodeA (laySlot p l), mnodeA (pEnd p l)), (F + 160, F + 168)] s t

/-- **`hs_path`**: `a0` layer, `a1` heap, `a2` leaf node (ColdSteps). -/
theorem path_run {s : MachineState} {F l H : Nat} {gp : HTPos} {p : VT × VT} (hF : Fr F) (hFvm : VM_HI + 304 ≤ F) (hl : l < 4) (hH8 : H % 8 = 0) (hHlo : 0x50000 ≤ H) (hH : H ≤ 0x100000)
    (hpc : s.pc = SG_PC_hs_path) (x2 : s.getReg .x2 = BitVec.ofNat 64 F) (x10 : s.getReg .x10 = BitVec.ofNat 64 l) (x11 : s.getReg .x11 = BitVec.ofNat 64 H)
    (x12 : s.getReg .x12 = BitVec.ofNat 64 (lfN l (gp.leafAt l))) (hD : PT s F (laySlot gp l)) (hh : PairAt s (BitVec.ofNat 64 H) (htShape l) p) :
    ∃ t k, k ≤ 130 ∧ ColdSteps s k k t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ PathPost gp l F (openPair p (leafRoute l (gp.leafAt l))) s t := by
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hf8 := hF.f8
  have hFlo : VM_HI ≤ F := by omega
  obtain ⟨hlf, hsh, hu, hus, h37, hn7, hn9, _, _, hnP⟩ := pos_nums gp hl
  obtain ⟨he, hw, hlen⟩ := route_ok l hl _ hlf
  have hlt := (lfN_lt l hl _ hlf).1
  have hpw : 2 ^ htHeight l ≤ 1024 := by interval_cases l <;> decide
  have hlen' : (leafRoute l (gp.leafAt l)).length = nP gp l := hlen
  have P := open_at hh he (fun h0 => by rw [h0, List.length_nil] at hlen'; omega)
  have hone := walk_div (leafRoute l (gp.leafAt l)) 1
  rw [hw, hlen'] at P; rw [hw, hlen'] at hone
  generalize openPair p (leafRoute l (gp.leafAt l)) = o at *
  generalize lfN l (gp.leafAt l) = n at *
  have hno := P.non
  rw [bv_ofNat_add, ← Nat.add_assoc] at hno
  obtain ⟨t1, s1, p1, v6, v12, w1, r1, m1⟩ := p0_run (hpc.trans (by decide)) hl (by omega) hH8 hH hf8 (by omega) hFlo x2 x10 x12 x11 hno hD
  obtain ⟨r, hr⟩ : ∃ r, nP gp l = r + 1 := ⟨nP gp l - 1, by omega⟩
  have h37' : laySlot gp l + nP gp l ≤ 37 := h37
  rw [hr] at h37'
  have hM : mnodeA (laySlot gp l) = 0x30a0 + 32 * laySlot gp l := rfl
  have hE : mnodeA (pEnd gp l) = mnodeA (laySlot gp l) + 32 * (r + 1) := by unfold mnodeA pEnd; rw [hr]; ring
  have hle : ∀ j, n / 2 / 2 ^ j < 2048 := fun j => (Nat.div_le_self _ _).trans_lt (by omega)
  obtain ⟨t, st, q, nd, w6, r2, m2⟩ := copy_run (N := nP gp l) hH8 hHlo hH (show n / 2 < 2048 by omega) hone P.mer P.len r 0 (mnodeA (laySlot gp l)) t1 (by omega) (by omega) (by omega) p1
    (fun i hi => node_frame m1 (by have := P.sib i hi; rwa [bv_ofNat_add] at this) (by have := xor1_lt (k := 11) (hle i) (by decide); omega) (by rng; omega))
    (by rw [pow_zero, Nat.div_one]; exact v12) ((r1 _ (by decide)).trans x11) v6
  have R : RegsPreserved [.x5, .x6, .x7, .x12, .x28] s t := r1.trans r2 (by decide) (by decide)
  obtain ⟨u, su, pu, wu, r3, m3⟩ := p2_run q hf8 hFlo (by omega) ((R _ (by decide)).trans x2)
  refine ⟨u, _, ?_, (s1.trans st).trans su, by rw [pu, R _ (by decide)], fun j hj => ?_, ?_, ?_, R.trans r3 (by decide) (by decide), fun a ha => ?_⟩
  · omega
  · have hh := nd j (by omega)
    rw [Nat.zero_add, show mnodeA (laySlot gp l) + 32 * j = mnodeA (laySlot gp l + j) by unfold mnodeA; ring] at hh
    have : mnodeA (laySlot gp l + j) = mnodeA (laySlot gp l) + 32 * j := by unfold mnodeA; ring
    exact node_frame m3 hh (by omega) (by rng; omega)
  · rw [fr m3 (by omega) (by rng; omega), fr m2 (by omega) (by rng; omega), w1]
  · rw [PT, wu, w6, hE]
  · rw [hE] at ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m3 a (by rng; omega), m2 a (by rng; omega), m1 a (by rng; omega)]

end ShrincsGolfCandidate.S2769.Machine.HtS

end E1HtSignPath
