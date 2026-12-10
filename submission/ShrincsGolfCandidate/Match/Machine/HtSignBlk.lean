import ShrincsGolfCandidate.Match.Machine.HtSignRest

/-! # the straight-line blocks of `ht_sign` up to the sibling leaf -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.GpRun

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block b1 := symRunGP {} GP3 GP4 (hsC 15 15) (hsP 15) 60
shrincs_block b2 := symRun {} (hsC 30 9) (hsP 30) 60
shrincs_block b3 := symRun {} (hsC 39 8) (hsP 39) 60
shrincs_block b4 := symRun {} (hsC 47 3) (hsP 47) 60
shrincs_block b5 := symRun {} (hsC 50 10) (hsP 50) 60
shrincs_block b6 := symRun {} (hsC 60 3) (hsP 60) 60
shrincs_block b6a := symRun {} (hsC 63 2) (hsP 63) 60
shrincs_block b7 := symRun {} (hsC 65 7) (hsP 65) 60
shrincs_block b8 := symRun {} (CODE_hs_coefs.take 5) SG_PC_hs_coefs 60
shrincs_block bL := symRun {} (hsC 134 1) (hsP 134) 60
shrincs_block bJ := symRun {} (hsC 135 1) (hsP 135) 60
shrincs_block bA := symRunGP3 {} GP3 (hsC 136 4) (hsP 136) 60

/-! ### Tools -/

macro "ev" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval, Result.obligs, Oblig.all,
    Oblig.holds, bv_ofNat_add, BitVec.add_zero, and_true, $ts,*])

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

theorem hs_steps' (i n : Nat) {r : Result} (h : symRun { noAlias := true } (hsC i n) (hsP i) 60 = some r) (hin : i + n ≤ CODE_ht_sign.length) (s : MachineState)
    (hpc : s.pc = hsP i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_SG_ht_sign i n hin) s hpc ho

theorem hs_stepsGP {cfg : Config} (i n : Nat) {r : Result} (h : symRunGP cfg GP3 GP4 (hsC i n) (hsP i) 60 = some r) (hin : i + n ≤ CODE_ht_sign.length) (s : MachineState)
    (hpc : s.pc = hsP i) (hgp : GpOk GP3 GP4 s) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRunGP_sound h (CodeAt.sub codeAt_SG_ht_sign i n hin) s hpc hgp ho

theorem hs_stepsGP3 {cfg : Config} (i n : Nat) {r : Result} (h : symRunGP3 cfg GP3 (hsC i n) (hsP i) 60 = some r) (hin : i + n ≤ CODE_ht_sign.length) (s : MachineState)
    (hpc : s.pc = hsP i) (hgp : Gp3Ok GP3 s) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRunGP3_sound h (CodeAt.sub codeAt_SG_ht_sign i n hin) s hpc hgp ho

theorem posNat_lt (p : HTPos) : p.nat < 2 ^ 37 := by
  have h0 := p.lf0.isLt; have h1 := p.lf1.isLt; have h2 := p.lf2.isLt; have h3 := p.lf3.isLt
  simp only [htN] at h0 h1 h2 h3
  unfold HTPos.nat; omega

/-! ### From the start of a layer to its sibling leaf -/

section
variable {l : Nat} (hl : l < 4)
include hl

theorem b1_run {s : MachineState} {gd : GoodDigest} (hpc : s.pc = hsP 15) (hgp : GpRun.GpOk GpRun.GP3 GpRun.GP4 s) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) (hgd : DigestInMem s gd) :
    ∃ t, Steps signImage s 15 15 t ∧ t.pc = SG_PC_leaf_pos ∧ t.getReg .x1 = hsP 30 ∧ t.getReg .x10 = BitVec.ofNat 64 (gd.pos.leafAt l) ∧
      t.getReg .x11 = BitVec.ofNat 64 (htDeep l) ∧ t.getReg .x21 = BitVec.ofNat 64 (htTree l gd.pos.nat) ∧ t.getReg .x22 = BitVec.ofNat 64 (gd.pos.leafAt l) ∧
      t.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l) ∧ RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x21, .x22, .x27, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have m0 := mv.h; have m2 := mv.off; have m13 := mv.deep
  have g0 := hgd.pos; have g1 := hgd.leaf l hl
  simp only [bv_ofNat_add, hR, ADDR_POS] at m0 m2 m13 g0 g1
  have e7 := shlN (a := l) (k := 7) (by decide) (by omega)
  have e3 := shlN (a := l) (k := 3) (by decide) (by omega)
  have a0 : l * 2 ^ 7 + 16775792 = 16775792 + 128 * l := by omega
  have a2 : l * 2 ^ 7 + 16775808 = 16775792 + 128 * l + 16 := by omega
  have a13 : l * 2 ^ 7 + 16775896 = 16775792 + 128 * l + 104 := by omega
  have a3 : l * 2 ^ 3 + 4328 = 4320 + (8 + 8 * l) := by omega
  refine ⟨_, hs_stepsGP 15 15 b1 (by decide) s hpc hgp ?_, by simp only [Result.toState_pc, b1.res, E.eval], rfl, ?_, ?_, ?_, ?_, ?_, SymState.regsPreservedGP rfl s _ hgp, SymState.memEq_of_nil rfl s _⟩
  all_goals ev [b1.res, h20, sh7, sh3, e7, e3, a0, a2, a13, a3, m0, m2, m13, g0, g1]
  · simp only [accN0 (a := 16775792 + 128 * l) (by omega) (by omega), accN0 (a := 16775792 + 128 * l + 16) (by omega) (by omega),
      accN0 (a := 16775792 + 128 * l + 104) (by omega) (by omega), accN0 (a := 4320 + (8 + 8 * l)) (by omega) (by omega), and_true]
    try decide
  · have hh : htHeight l + htBitOffset l < 64 := by interval_cases l <;> decide
    rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hh, bv_shr_ofNat_eq _ _ (lt_trans (posNat_lt gd.pos) (by decide)), htTree, Nat.add_comm]

theorem b2_run {s : MachineState} {sh ix : Nat} (hpc : s.pc = hsP 30) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l))
    (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) (hsh : sh ≤ 1) (h10 : s.getReg .x10 = BitVec.ofNat 64 ix) (h11 : s.getReg .x11 = BitVec.ofNat 64 sh) :
    ∃ t, Steps signImage s 9 9 t ∧ t.pc = (if l = 3 then hsP 39 else hsP 134) ∧ t.getReg .x23 = BitVec.ofNat 64 (2 ^ (htHeight l - sh) + ix) ∧
      t.getReg .x24 = BitVec.ofNat 64 sh ∧ t.getReg .x25 = 0x100000#64 ∧ RegsPreserved [.x5, .x6, .x23, .x24, .x25] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have m0 := mv.h
  rw [← h27] at m0
  have hh : 9 ≤ htHeight l ∧ htHeight l ≤ 10 := by interval_cases l <;> decide
  refine ⟨_, hs_steps 30 9 b2 (by decide) s hpc ?_, ?_, ?_, rfl |>.trans h11, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · ev [b2.res, h27]; exact accN0 (by omega) (by omega)
  · ev [b2.res, h20, bne_iff_ne]
    by_cases h : l = 3
    · rw [if_pos h, if_neg (by rw [h]; exact fun h => h rfl)]
    · rw [if_neg h, if_pos (ofNat_ne (by omega) (by decide) h)]
  · ev [b2.res, m0, h10, h11]
    rw [bv_ofNat_sub (by omega) (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), shlN (a := 1) (by omega) (by
      rw [Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)), bv_ofNat_add, Nat.one_mul]
end

/-- Word 152: layer 0 reads its sibling leaf, layers 1 and 2 make it. -/
theorem bL_run {s : MachineState} {l : Nat} (hpc : s.pc = hsP 134) (hl : l < 4) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) :
    ∃ t, Steps signImage s 1 1 t ∧ t.pc = (if l = 0 then hsP 136 else hsP 135) ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, hs_steps 134 1 bL (by decide) s hpc (by simp [Result.obligs, bL.res, Oblig.all]), ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  ev [bL.res, h20, beq_iff_eq]
  by_cases h : l = 0
  · subst h; rw [if_pos rfl]; decide
  · rw [if_neg h, if_neg (ofNat_ne (by omega) (by decide) h)]

theorem bJ_run {s : MachineState} (hpc : s.pc = hsP 135) : ∃ t, Steps signImage s 1 1 t ∧ t.pc = hsP 47 ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, hs_steps 135 1 bJ (by decide) s hpc (by simp [Result.obligs, bJ.res, Oblig.all]), by simp only [Result.toState_pc, bJ.res, E.eval]; decide,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

/-- Words 154 to 158: the sibling leaf of layer 0, from `ADDR_AUTH0`. -/
theorem bA_run {s : MachineState} {nd : Node} (hpc : s.pc = hsP 136) (hgp : Gp3Ok GP3 s) (hm : NodeAt s (BitVec.ofNat 64 0x1360) nd) :
    ∃ t, Steps signImage s 4 4 t ∧ t.pc = hsP 60 ∧ NodeRegs t .x10 .x11 .x12 nd ∧ RegsPreserved [.x5, .x10, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨m0, m1, m2⟩ := hm
  simp only [bv_ofNat_add, Nat.reduceAdd] at m0 m1 m2
  refine ⟨_, hs_stepsGP3 136 4 bA (by decide) s hpc hgp ?_, by simp only [Result.toState_pc, bA.res, E.eval]; decide, ⟨?_, ?_, ?_⟩, SymState.regsPreservedGP3 rfl s _ hgp, SymState.memEq_of_nil rfl s _⟩
  all_goals ev [bA.res]
  all_goals first | exact m0 | exact m1 | exact m2 | decide

/-- The path node of height `j` next to heap index `n`. -/
theorem b3_run {s : MachineState} {n : Nat} {nd : Node} (hpc : s.pc = hsP 39) (hn : n < 2048) (h23 : s.getReg .x23 = BitVec.ofNat 64 n)
    (hm : NodeAt s (BitVec.ofNat 64 (0x50000 + 32 * (n ^^^ 1))) nd) :
    ∃ t, Steps signImage s 8 8 t ∧ t.pc = hsP 60 ∧ NodeRegs t .x10 .x11 .x12 nd ∧ t.getReg .x25 = 0x50000#64 ∧
      RegsPreserved [.x5, .x10, .x11, .x12, .x25] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hx : n ^^^ 1 < 2048 := xor1_lt (k := 11) hn (by decide)
  obtain ⟨m0, m1, m2⟩ := hm
  simp only [bv_ofNat_add] at m1 m2
  have e5 := shlN (a := n ^^^ 1) (k := 5) (by decide) (by omega)
  have a0 : (n ^^^ 1) * 2 ^ 5 + 327680 = 0x50000 + 32 * (n ^^^ 1) := by omega
  have a1 : (n ^^^ 1) * 2 ^ 5 + 327688 = 0x50000 + 32 * (n ^^^ 1) + 8 := by omega
  have a2 : (n ^^^ 1) * 2 ^ 5 + 327696 = 0x50000 + 32 * (n ^^^ 1) + 16 := by omega
  refine ⟨_, hs_steps 39 8 b3 (by decide) s hpc ?_, by simp only [Result.toState_pc, b3.res, E.eval]; decide, ⟨?_, ?_, ?_⟩, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  all_goals ev [b3.res, h23, xor1N (show n < 2 ^ 16 by omega), sh5, e5, a0, a1, a2, m0, m1, m2]
  generalize n ^^^ 1 = y at *
  exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩

/-- `jal hs_coefs` from either place, then the jump to `coefs`. -/
theorem b8_run {s : MachineState} {l tree lf : Nat} (hpc : s.pc = SG_PC_hs_coefs) (hl : l < 4) (hlf : lf < 1024) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l)) (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) :
    ∃ t, Steps signImage s 5 5 t ∧ t.pc = SG_PC_mulmod + FIELD_coefs ∧ t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧
      t.getReg .x12 = BitVec.ofNat 64 (lf / 4) ∧ t.getReg .x13 = BitVec.ofNat 64 (htN l) ∧
      RegsPreserved [.x10, .x11, .x12, .x13] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have hc : CodeAt signImage SG_PC_hs_coefs (CODE_hs_coefs.take 5) := by have := CodeAt.sub codeAt_SG_hs_coefs 0 5 (by decide); simpa using this
  have m1 := mv.n
  simp only [bv_ofNat_add] at m1
  refine ⟨_, symRun_sound b8 hc s hpc ?_, by simp only [Result.toState_pc, b8.res, E.eval]; decide, rfl |>.trans h20, rfl |>.trans h21, ?_, ?_, SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _⟩
  · ev [b8.res, h27]; exact accN0 (by omega) (by omega)
  · ev [b8.res, h22, sh2]; exact bv_shr_ofNat_eq lf 2 (by omega)
  · ev [b8.res, h27, m1]

theorem b4_run {s : MachineState} (hpc : s.pc = hsP 47) : ∃ t, Steps signImage s 3 3 t ∧ t.pc = SG_PC_hs_coefs ∧ t.getReg .x1 = hsP 50 ∧ t.getReg .x14 = 0x4700#64 ∧
    RegsPreserved [.x1, .x14] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, hs_steps 47 3 b4 (by decide) s hpc (by simp [Result.obligs, b4.res, Oblig.all]), by simp only [Result.toState_pc, b4.res, E.eval], rfl, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem b5_run {s : MachineState} {l tree lf : Nat} (hpc : s.pc = hsP 50) (hl : l < 4) (hlf : lf < 1024) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l)) (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) :
    ∃ t, Steps signImage s 10 10 t ∧ t.pc = SG_PC_ht_leaf ∧ t.getReg .x1 = hsP 60 ∧ t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧
      t.getReg .x12 = BitVec.ofNat 64 (lf ^^^ 1) ∧ t.getReg .x13 = 0#64 ∧ t.getReg .x14 = BitVec.ofNat 64 (htL l) ∧ t.getReg .x15 = BitVec.ofNat 64 (htW l - 1) ∧
      t.getReg .x16 = 0x4700#64 ∧ RegsPreserved [.x1, .x10, .x11, .x12, .x13, .x14, .x15, .x16] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have m3 := mv.L; have m4 := mv.w
  simp only [bv_ofNat_add] at m3 m4
  obtain ⟨W, hW⟩ : ∃ W, htW l = W + 1 := ⟨htW l - 1, by have := nums hl; omega⟩
  have := nums hl
  refine ⟨_, hs_steps 50 10 b5 (by decide) s hpc ?_, by simp only [Result.toState_pc, b5.res, E.eval], rfl, rfl |>.trans h20, rfl |>.trans h21, ?_, rfl, ?_, ?_, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · ev [b5.res, h27]; exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩
  · ev [b5.res, h22]; exact xor1N (by omega)
  · ev [b5.res, h27, m3]
  · simp only [Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, b5.res, h27, bv_ofNat_add 16775792, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl]
    rw [bv_ofNat_add, m4, hW, ofNat_dec (by omega)]; rfl

/-- The sibling leaf goes to the frame. -/
theorem b6_run {s : MachineState} {nd : Node} {F : Nat} (hpc : s.pc = hsP 60) (hF8 : F % 8 = 0) (hF : F + 224 ≤ 2 ^ 24) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (hn : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ t, Steps signImage s 3 3 t ∧ t.pc = hsP 63 ∧ NodeAt t (BitVec.ofNat 64 (F + 168)) nd ∧ RegsPreserved [] s t ∧ MemEqOutside [(F + 168, F + 192)] s t := by
  have q : ∀ i j : Nat, i < 200 → j < 200 → i ≠ j → BitVec.ofNat 64 (F + i) ≠ BitVec.ofNat 64 (F + j) := fun i j hi hj h => ofNat_ne (by omega) (by omega) (by omega)
  refine ⟨_, hs_steps 60 3 b6 (by decide) s hpc ?_, by simp only [Result.toState_pc, b6.res, E.eval]; decide, ⟨?_, ?_, ?_⟩,
    SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [b6.res, h2, hn.1, hn.2.1, hn.2.2, Nat.add_assoc, Nat.reduceAdd]
  · exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩
  · simp [q]
  · simp [q]
  · simp
  · rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]

theorem b6a_run {s : MachineState} {l : Nat} (hpc : s.pc = hsP 63) (hl : l < 4) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l))
    (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = SG_PC_divmod_128_64 ∧ t.getReg .x1 = hsP 65 ∧ t.getReg .x12 = BitVec.ofNat 64 (htCarryT l) ∧
      RegsPreserved [.x1, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have m3 := mv.T
  simp only [bv_ofNat_add] at m3
  refine ⟨_, hs_steps 63 2 b6a (by decide) s hpc ?_, by simp only [Result.toState_pc, b6a.res, E.eval], rfl, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · ev [b6a.res, h27]; exact accN0 (by omega) (by omega)
  · ev [b6a.res, h27, m3]

/-- Store of the quotient. Round 0 goes to the repeated message call, the others to the tree below. -/
theorem b7_run {s : MachineState} {l : Nat} (hpc : s.pc = hsP 65) (hl : l < 4) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) :
    ∃ t, Steps signImage s 7 7 t ∧ t.pc = (if l = 0 then hsP 113 else hsP 72) ∧ t.getReg .x8 = s.getReg .x12 ∧ t.getMem (BitVec.ofNat 64 (0x10a0 + 16 * l)) = s.getReg .x10 ∧
      t.getMem (BitVec.ofNat 64 (0x10a0 + 16 * l + 8)) = s.getReg .x11 ∧ RegsPreserved [.x5, .x6, .x8] s t ∧ MemEqOutside [(0x10a0 + 16 * l, 0x10a0 + 16 * l + 16)] s t := by
  have e4 := shlN (a := l) (k := 4) (by decide) (by omega)
  have a0 : l * 2 ^ 4 + 4256 = 0x10a0 + 16 * l := by omega
  have a1 : l * 2 ^ 4 + 4264 = 0x10a0 + 16 * l + 8 := by omega
  refine ⟨_, hs_steps 65 7 b7 (by decide) s hpc ?_, ?_, rfl, ?_, ?_,
    SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [b7.res, h20, sh4, e4, a0, a1, beq_iff_eq]
  · exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩
  · by_cases h : l = 0
    · rw [if_pos h, if_pos (by rw [h])]
    · rw [if_neg h, if_neg (ofNat_ne (by omega) (by decide) h)]
  · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]; exact if_pos trivial
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]

end ShrincsGolfCandidate.S2769.Machine.HtS
