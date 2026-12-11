import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.Match.Machine.HtSignOpen
import ShrincsGolfCandidate.Match.Machine.SgSave

/-! # `hs_pre0`: the sibling leaf of layer 0 and the block `UB`, then `bgs_sign` (`Pre0Spec` from `BgsSpec`)

The routine keeps `ra`, `s4`, `s5`, `s6`, `s11` in a frame of 48 bytes, makes the coefficients of the group of the sibling leaf of layer 0 (`hs_coefs`, to
`0x4700`), the leaf (`ht_leaf`), keeps it at `ADDR_AUTH0`, divides it by the carry radix (`divmod_128_64`), writes `UB` and enters `bgs_sign` with the frame
popped. -/

namespace ShrincsGolfCandidate.S2769.Machine.Pre0P

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

abbrev pP (i : Nat) : Word := SG_PC_hs_pre0 + BitVec.ofNat 64 (4 * i)
abbrev pC (i n : Nat) : List (BitVec 32) := (CODE_hs_pre0.drop i).take n

shrincs_block q2 := symRunAux {} (pC 2 10) (pP 2) 60 σGP
shrincs_block q3 := symRun {} (pC 12 1) (pP 12) 60
shrincs_block q4 := symRunAux {} (pC 13 3) (pP 13) 60 σGP
shrincs_block q5 := symRun {} (pC 16 2) (pP 16) 60
shrincs_block q6 := symRun {} (pC 18 1) (pP 18) 60
shrincs_block q8 := symRun {} (pC 19 1) (pP 19) 60
shrincs_block q9 := symRun {} (pC 20 2) (pP 20) 60
shrincs_block qR := symRun {} ((CODE_restore.drop 0).take 14) 0x1000#64 30
shrincs_block hc5 := symRun {} (CODE_hs_coefs.take 5) SG_PC_hs_coefs 60

macro "pev" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval, Result.obligs, Oblig.all,
    Oblig.holds, bv_ofNat_add, BitVec.add_zero, and_true, $ts,*])

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun h' => by
  have := congrArg BitVec.toNat h'; rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this; exact h this

/-- Words written to one range. -/
theorem memOne {s t : MachineState} {lo hi : Nat} (hhi : hi < 2 ^ 64) (h : ∀ a : Word, (∀ n : Nat, lo ≤ n → n < hi → a ≠ BitVec.ofNat 64 n) → t.getMem a = s.getMem a) :
    MemEqOutside [(lo, hi)] s t := fun a ha => h a (by rintro n h1 h2 rfl; have := ha _ List.mem_cons_self; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp only at this; omega)

theorem p_steps (i n : Nat) {r : Result} (h : symRun {} (pC i n) (pP i) 60 = some r) (hin : i + n ≤ CODE_hs_pre0.length) (s : MachineState)
    (hpc : s.pc = pP i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_SG_hs_pre0 i n hin) s hpc ho

theorem p_stepsGP (i n : Nat) {r : Result} (h : symRunAux {} (pC i n) (pP i) 60 σGP = some r) (hin : i + n ≤ CODE_hs_pre0.length) (s : MachineState)
    (hpc : s.pc = pP i) (h3 : s.getReg .x3 = 0x1000#64) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRunGP_sound h (CodeAt.sub codeAt_SG_hs_pre0 i n hin) s hpc h3 ho

theorem ret_pP {i : Nat} (hi : i < 22) : pP i &&& ~~~1#64 = pP i := by
  apply bv_and_not_one_of_even; rw [pP, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp only [SG_PC_hs_pre0, BitVec.toNat_ofNat]; omega

theorem xor1N {n : Nat} (h : n < 2 ^ 16) : BitVec.ofNat 64 n ^^^ 1#64 = BitVec.ofNat 64 (n ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (n := n) (by omega), bv_ofNat_toNat_of_lt (n := n ^^^ 1) (lt_trans (Nat.xor_lt_two_pow h (by decide)) (by decide))]; rfl

theorem ofNat_dec {n : Nat} (h : n + 1 < 2 ^ 64) : BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 1 + 18446744073709551615#64 = 0#64 by decide, BitVec.add_zero]

theorem node_val {nd : Node} (h : InMerkle nd) : (nodeLo0 nd).toNat + (nodeLo1 nd).toNat * 2 ^ 64 = nd.toNat := by
  simp only [nodeLo0, nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  simp only [InMerkle, MERKLE_RADIX, HI_A] at h
  omega

theorem coef_frame {rs : List (Nat × Nat)} {s t : MachineState} {a : Nat} {cs : List Nat} (hm : MemEqOutside rs s t) (h : CoefAt s (BitVec.ofNat 64 a) cs) (ha : a < 2 ^ 32)
    (hr : ∀ rng ∈ rs, rng.2 ≤ a ∨ a + 296 ≤ rng.1) : CoefAt t (BitVec.ofNat 64 a) cs := by
  have := h.len
  refine ⟨h.pos, h.len, h.lt, fun i hi => ?_, (hm _ fun r hrm => ?_).trans h.last⟩
  · rw [← BitVec.ofNat_add]; exact HtS.node_frame hm (by rw [BitVec.ofNat_add]; exact h.mem i hi) (by omega) fun r hrm => by have := hr r hrm; omega
  · have := hr r hrm
    rw [show (288#64 : Word) = BitVec.ofNat 64 288 from rfl, HtS.ofN (by omega)]; omega

theorem hdr0 : ∀ lf < 1024, BitVec.ofNat 64 lf <<< 12 ||| 4#64 = BitVec.ofNat 64 (4 + lf * 2 ^ 12) := by decide +kernel

/-! ### The blocks -/

theorem q01_run {s : MachineState} {F : Nat} (hpc : s.pc = pP 0) (hF8 : F % 8 = 0) (hFM : F + 112 ≤ 2 ^ 24) (h2 : s.getReg .x2 = BitVec.ofNat 64 (F + 112)) :
    ∃ t, Steps signImage s 16 16 t ∧ t.pc = pP 2 ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧
      RegsPreserved [.x2, .x29] s t ∧ MemEqOutside [(F, F + 112)] s t ∧
      ∀ i, i < 13 → t.getMem (BitVec.ofNat 64 (F + (96 - 8 * i))) = s.getReg (SgSave.saveReg i) := by
  have hms : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨t, st, tp, t2, tr, ts, tm⟩ := SgSave.pro_spec (CodeAt.sub codeAt_SG_hs_pre0 0 2 (by decide +kernel)) 0 (by decide)
    0xf90#12 0x1ff6d8#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide) s (hpc.trans (by decide)) F
    (SgSave.sp_sub 112 _ h2 (by decide) (by decide) (by omega)) hF8 (by omega)
  refine ⟨t, st, tp.trans (by decide), t2, fun r hr => tr r (by intro h; subst h; exact hr (by decide)) (by intro h; subst h; exact hr (by decide)),
    SgSave.save_out (by omega) tm 112 (by decide), fun i hi => ts i (by omega) hi⟩

theorem q2_run {s : MachineState} {gd : GoodDigest} (hpc : s.pc = pP 2) (h3 : s.getReg .x3 = 0x1000#64) (hro : RodataAt s) (hgd : DigestInMem s gd) :
    ∃ t, Steps signImage s 10 10 t ∧ t.pc = SG_PC_hs_coefs ∧ t.getReg .x1 = pP 12 ∧ t.getReg .x20 = BitVec.ofNat 64 (0 : Nat) ∧
      t.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * 0) ∧ t.getReg .x21 = BitVec.ofNat 64 (htTree 0 gd.pos.nat) ∧ t.getReg .x22 = BitVec.ofNat 64 (gd.pos.leafAt 0) ∧
      t.getReg .x14 = 0x4700#64 ∧ RegsPreserved [.x1, .x5, .x7, .x14, .x20, .x21, .x22, .x27] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have r0 : s.getMem (BitVec.ofNat 64 RODATA_LO) = BitVec.ofNat 64 9 := (hro 0 (by decide)).trans (by decide)
  have g0 := hgd.pos
  have g1 := hgd.leaf 0 (by decide)
  have hp : gd.pos.nat < 2 ^ 40 := by
    have h0 : gd.pos.lf0.val < 512 := gd.pos.lf0.isLt
    have h1 : gd.pos.lf1.val < 992 := gd.pos.lf1.isLt
    have h2 : gd.pos.lf2.val < 512 := gd.pos.lf2.isLt
    have h3 : gd.pos.lf3.val < 412 := gd.pos.lf3.isLt
    unfold HTPos.nat; omega
  simp only [ADDR_POS, bv_ofNat_add] at g0 g1
  refine ⟨_, p_stepsGP 2 10 q2 (by decide) s hpc h3 (by simp [Result.obligs, q2.res, Oblig.all]), by simp only [Result.toState_pc, q2.res, E.eval] <;> decide, rfl, rfl, rfl, ?_, ?_, rfl,
    regsPreservedGP rfl rfl s _ h3, SymState.memEq_of_nil rfl s _⟩
  · pev [q2.res]
    have r0' : s.getMem 16775792#64 = 9#64 := r0
    rw [g0, r0', show (9#64 : Word).toNat % 64 = 9 from rfl, bv_shr_ofNat_eq _ _ (by omega)]; rfl
  · pev [q2.res]
    simp only [Nat.mul_zero, Nat.add_zero, Nat.reduceAdd] at g1
    exact g1

theorem q3_run {s : MachineState} {tree lf : Nat} (hpc : s.pc = pP 12) (hlf : lf < 1024) (h20 : s.getReg .x20 = BitVec.ofNat 64 0) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * 0)) (mv : HtS.MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * 0)) 0) :
    ∃ t, Steps signImage s 11 11 t ∧ t.pc = SG_PC_ht_leaf ∧ t.getReg .x1 = pP 13 ∧ t.getReg .x10 = BitVec.ofNat 64 0 ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧
      t.getReg .x12 = BitVec.ofNat 64 (lf ^^^ 1) ∧ t.getReg .x13 = BitVec.ofNat 64 0 ∧ t.getReg .x14 = BitVec.ofNat 64 (htL 0) ∧ t.getReg .x15 = BitVec.ofNat 64 (htW 0 - 1) ∧
      t.getReg .x16 = 0x4700#64 ∧ RegsPreserved [.x1, .x10, .x11, .x12, .x13, .x14, .x15, .x16] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have s1 : Steps signImage s 1 1 (q3.res.toState s) := p_steps 12 1 q3 (by decide) s hpc (by simp [Result.obligs, q3.res, Oblig.all])
  have p1 : (q3.res.toState s).pc = SG_PC_hs_leaf := by simp only [Result.toState_pc, q3.res, E.eval]
  have v1 : (q3.res.toState s).getReg .x1 = pP 13 := rfl
  have r1 : RegsPreserved [.x1] s (q3.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (q3.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have mv1 : HtS.MetaV (q3.res.toState s) (BitVec.ofNat 64 (RODATA_LO + 128 * 0)) 0 :=
    ⟨(m1 _).trans mv.h, (m1 _).trans mv.n, (m1 _).trans mv.off, (m1 _).trans mv.L, (m1 _).trans mv.w, (m1 _).trans mv.T,
      (m1 _).trans mv.cap, (m1 _).trans mv.lim, (m1 _).trans mv.N0, (m1 _).trans mv.N1, (m1 _).trans mv.ba, (m1 _).trans mv.deep, (m1 _).trans mv.chn⟩
  obtain ⟨t, s2, p2, w10, w11, w12, w13, w14, w15, w16, r2, m2⟩ :=
    HtS.hs_leaf_run p1 (by decide) hlf ((r1 _ (by decide)).trans h20) ((r1 _ (by decide)).trans h21) ((r1 _ (by decide)).trans h22) ((r1 _ (by decide)).trans h27) mv1
  exact ⟨t, s1.trans s2, p2, (r2 _ (by decide)).trans v1, w10, w11, w12, w13, w14, w15, w16, r1.trans r2 (by decide) (by decide), fun a => (m2 a).trans (m1 a)⟩

theorem q4_run {s : MachineState} {nd : Node} (hpc : s.pc = pP 13) (h3 : s.getReg .x3 = 0x1000#64) (hn : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ t, Steps signImage s 3 3 t ∧ t.pc = pP 16 ∧ NodeAt t ADDR_AUTH0 nd ∧ RegsPreserved [.x5] s t ∧ MemEqOutside [(0x1360, 0x1378)] s t := by
  refine ⟨_, p_stepsGP 13 3 q4 (by decide) s hpc h3 (by simp [Result.obligs, q4.res, Oblig.all]), by simp only [Result.toState_pc, q4.res, E.eval] <;> decide, ⟨?_, ?_, ?_⟩,
    regsPreservedGP rfl rfl s _ h3, memOne (by decide) fun a ha => ?_⟩
  all_goals pev [q4.res, hn.1, hn.2.1, hn.2.2]
  iterate 3 (· first | rfl | simp [ADDR_AUTH0])
  · exact ((if_neg (ha 4976 (by decide) (by decide))).trans ((if_neg (ha 4968 (by decide) (by decide))).trans (if_neg (ha 4960 (by decide) (by decide)))))

theorem q5_run {s : MachineState} (hpc : s.pc = pP 16) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * 0)) (mv : HtS.MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * 0)) 0) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = SG_PC_divmod_128_64 ∧ t.getReg .x1 = pP 18 ∧ t.getReg .x12 = BitVec.ofNat 64 (htCarryT 0) ∧
      RegsPreserved [.x1, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have m := mv.T
  simp only [bv_ofNat_add] at m
  refine ⟨_, p_steps 16 2 q5 (by decide) s hpc ?_, by simp only [Result.toState_pc, q5.res, E.eval], rfl, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · pev [q5.res, h27]; exact HtS.accN0 (by unfold RODATA_LO; omega) (by unfold RODATA_LO; omega)
  · pev [q5.res, h27, m]

theorem q67_run {s : MachineState} {tree lf cr : Nat} (hpc : s.pc = pP 18) (hlf : lf < 1024) (h20 : s.getReg .x20 = BitVec.ofNat 64 0) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (h12 : s.getReg .x12 = BitVec.ofNat 64 cr) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * 0))
    (mv : HtS.MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * 0)) 0) :
    ∃ t, Steps signImage s 18 18 t ∧ t.pc = pP 19 ∧ t.getMem (ubA 0) = BitVec.ofNat 64 (4 + lf * 2 ^ 12) ∧
      t.getMem (ubA 8) = BitVec.ofNat 64 tree ∧ t.getMem (ubA 48) = 0#64 ∧ t.getMem (ubA 56) = 0#64 ∧ t.getMem (ubA 96) = BitVec.ofNat 64 cr ∧
      t.getMem (ubA 104) = BitVec.ofNat 64 (RODATA_LO + 128 * 0) ∧ t.getMem (ubA 112) = BitVec.ofNat 64 (mTop 4) ∧
      t.getMem (ubA 120) = BitVec.ofNat 64 SKIP_K ∧ t.getMem (ubA 144) = 0#64 ∧
      RegsPreserved [.x1, .x5, .x6, .x7] s t ∧ MemEqOutside [(ADDR_UB, ADDR_UB + 152)] s t := by
  have s1 : Steps signImage s 1 1 (q6.res.toState s) := p_steps 18 1 q6 (by decide) s hpc (by simp [Result.obligs, q6.res, Oblig.all])
  have p1 : (q6.res.toState s).pc = SG_PC_hs_ub := by simp only [Result.toState_pc, q6.res, E.eval]
  have v1 : (q6.res.toState s).getReg .x1 = pP 19 := rfl
  have r1 : RegsPreserved [.x1] s (q6.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (q6.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hm := mv.cap
  simp only [if_pos, show (56#64 : Word) = BitVec.ofNat 64 56 from rfl, bv_ofNat_add] at hm
  obtain ⟨t, s2, p2, u0, u8, u48, u56, u96, u104, u112, u120, u144, r2, m2⟩ :=
    HtS.hs_ub_run (l := 0) p1 (by decide) hlf ((r1 _ (by decide)).trans h20) ((r1 _ (by decide)).trans h21)
      ((r1 _ (by decide)).trans h22) ((r1 _ (by decide)).trans h12) ((r1 _ (by decide)).trans h27) ((m1 _).trans hm)
  rw [v1, ret_pP (by decide)] at p2
  simp only [Nat.zero_mul, Nat.add_zero] at u0
  exact ⟨t, s1.trans s2, p2, u0, u8, u48, u56, u96, u104, u112, u120, u144, r1.trans r2 (by decide) (by decide), fun a ha => (m2 a ha).trans (m1 a)⟩

theorem q8_run {s : MachineState} (hpc : s.pc = pP 19) :
    ∃ t, Steps signImage s 1 1 t ∧ t.pc = SG_PC_bgs_sign ∧ t.getReg .x1 = pP 20 ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, p_steps 19 1 q8 (by decide) s hpc (by simp [Result.obligs, q8.res, Oblig.all]), by simp only [Result.toState_pc, q8.res, E.eval] <;> decide, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem q9_run {s0 s : MachineState} {F : Nat} (hpc : s.pc = pP 20) (hF8 : F % 8 = 0) (hFM : F + 112 ≤ 2 ^ 24) (h2 : s.getReg .x2 = BitVec.ofNat 64 F)
    (hsav : ∀ i, i < 13 → s.getMem (BitVec.ofNat 64 (F + (96 - 8 * i))) = s0.getReg (SgSave.saveReg i)) :
    ∃ t, Steps signImage s 17 17 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (F + 112) ∧
      (∀ r ∈ [Reg.x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27], t.getReg r = s0.getReg r) ∧
      RegsPreserved [.x1, .x2, .x5, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hms : MEMORY_BYTES = 2 ^ 24 := rfl
  have r1 := p_steps 20 2 q9 (by decide) s hpc (by simp [Result.obligs, q9.res, Oblig.all])
  set u := q9.res.toState s with hu
  have ur : RegsPreserved [.x5] s u := SymState.regsPreserved rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u2 : u.getReg .x2 = BitVec.ofNat 64 F := (ur .x2 (by decide)).trans h2
  have u5 : u.getReg .x5 = BitVec.ofNat 64 (F + 112) := by
    rw [hu, Result.toState_getReg]; dsimp only [q9.res, RegFile.get, E.eval, BinOp.eval]; rw [h2]; exact bv_ofNat_add F 112
  have up : u.pc = SG_PC_restore + BitVec.ofNat 64 (4 * 0) := by rw [hu, Result.toState_pc]; dsimp only [q9.res, E.eval]; decide
  have r2 := symRun_reloc qR rfl (CodeAt.sub codeAt_SG_restore 0 14 (by decide)) u up (by
    simp only [Result.obligs, qR.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, u2, bv_ofNat_add, BitVec.add_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact HtS.accN0 (by omega) (by omega))
  set v := qR.res.st.toState u _ with hv
  have vr : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] u v := SymState.regsPreserved rfl u _
  have vm : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have vp : v.pc = SG_PC_restore + BitVec.ofNat 64 (4 * 14) := by rw [hv, SymState.toState_pc]; exact bv_reloc_off _ _ _ _ (by simp [qR.res, E.eval])
  have r3 := Steps.of_ret codeAt_SG_restore 14 rfl v vp
  have ld : ∀ (r : Reg) (i : Nat), i < 13 → r = SgSave.saveReg i → v.getReg r = u.getMem (u.getReg .x2 + BitVec.ofNat 64 (96 - 8 * i)) → v.getReg r = s0.getReg r := by
    intro r i hi hr h; rw [h, u2, um, bv_ofNat_add, hsav i hi, ← hr]
  have g1 : v.getReg .x1 = s0.getReg .x1 := ld _ 12 (by decide) rfl (by rw [hv, SymState.toState_getReg]; simp [qR.res, RegFile.get, E.eval, BinOp.eval])
  have g8 : v.getReg .x8 = s0.getReg .x8 := ld _ 11 (by decide) rfl (by rw [hv, SymState.toState_getReg]; simp [qR.res, RegFile.get, E.eval, BinOp.eval])
  have g9 : v.getReg .x9 = s0.getReg .x9 := ld _ 10 (by decide) rfl (by rw [hv, SymState.toState_getReg]; simp [qR.res, RegFile.get, E.eval, BinOp.eval])
  have g18 : v.getReg .x18 = s0.getReg .x18 := ld _ 9 (by decide) rfl (by rw [hv, SymState.toState_getReg]; simp [qR.res, RegFile.get, E.eval, BinOp.eval])
  have g19 : v.getReg .x19 = s0.getReg .x19 := ld _ 8 (by decide) rfl (by rw [hv, SymState.toState_getReg]; simp [qR.res, RegFile.get, E.eval, BinOp.eval])
  have g20 : v.getReg .x20 = s0.getReg .x20 := ld _ 7 (by decide) rfl (by rw [hv, SymState.toState_getReg]; simp [qR.res, RegFile.get, E.eval, BinOp.eval])
  have g21 : v.getReg .x21 = s0.getReg .x21 := ld _ 6 (by decide) rfl (by rw [hv, SymState.toState_getReg]; simp [qR.res, RegFile.get, E.eval, BinOp.eval])
  have g22 : v.getReg .x22 = s0.getReg .x22 := ld _ 5 (by decide) rfl (by rw [hv, SymState.toState_getReg]; simp [qR.res, RegFile.get, E.eval, BinOp.eval])
  have g23 : v.getReg .x23 = s0.getReg .x23 := ld _ 4 (by decide) rfl (by rw [hv, SymState.toState_getReg]; simp [qR.res, RegFile.get, E.eval, BinOp.eval])
  have g24 : v.getReg .x24 = s0.getReg .x24 := ld _ 3 (by decide) rfl (by rw [hv, SymState.toState_getReg]; simp [qR.res, RegFile.get, E.eval, BinOp.eval])
  have g25 : v.getReg .x25 = s0.getReg .x25 := ld _ 2 (by decide) rfl (by rw [hv, SymState.toState_getReg]; simp [qR.res, RegFile.get, E.eval, BinOp.eval])
  have g26 : v.getReg .x26 = s0.getReg .x26 := ld _ 1 (by decide) rfl (by rw [hv, SymState.toState_getReg]; simp [qR.res, RegFile.get, E.eval, BinOp.eval])
  have g27 : v.getReg .x27 = s0.getReg .x27 := ld _ 0 (by decide) rfl (by rw [hv, SymState.toState_getReg]; simp [qR.res, RegFile.get, E.eval, BinOp.eval])
  have g2 : v.getReg .x2 = BitVec.ofNat 64 (F + 112) := by
    rw [← u5, hv, SymState.toState_getReg]; simp [qR.res, RegFile.get, E.eval, BinOp.eval]
  clear_value v u
  refine ⟨_, (r1.trans r2).trans r3, ?_, ?_, ?_, fun r hr => ?_, fun a => ?_⟩
  · show v.getReg .x1 &&& ~~~1#64 = _; rw [g1]
  · rw [MachineState.getReg_setPC, g2]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, MachineState.getReg_setPC]
    rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption
  · rw [MachineState.getReg_setPC, vr r (by revert hr; cases r <;> decide), ur r (by revert hr; cases r <;> decide)]
  · rw [MachineState.getMem_setPC, vm, um]


/-- The first five words of `hs_coefs`, before the field routine (as `HtS.b8_run`). -/
theorem b8_run {s : MachineState} {l tree lf : Nat} (hpc : s.pc = SG_PC_hs_coefs) (hl : l < 4) (hlf : lf < 1024) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l)) (mv : HtS.MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) :
    ∃ t, Steps signImage s 5 5 t ∧ t.pc = SG_PC_mulmod + FIELD_coefs ∧ t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧
      t.getReg .x12 = BitVec.ofNat 64 (lf / 4) ∧ t.getReg .x13 = BitVec.ofNat 64 (htN l) ∧
      RegsPreserved [.x10, .x11, .x12, .x13] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have hc : CodeAt signImage SG_PC_hs_coefs (CODE_hs_coefs.take 5) := by have := CodeAt.sub codeAt_SG_hs_coefs 0 5 (by decide); simpa using this
  have m1 := mv.n
  simp only [bv_ofNat_add] at m1
  refine ⟨_, symRun_sound hc5 hc s hpc ?_, by simp only [Result.toState_pc, hc5.res, E.eval] <;> decide, rfl |>.trans h20, rfl |>.trans h21, ?_, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · pev [hc5.res, h27]; exact HtS.accN0 (by omega) (by omega)
  · pev [hc5.res, h22, show (2#64 : Word).toNat % 64 = 2 from rfl]; exact bv_shr_ofNat_eq lf 2 (by omega)
  · pev [hc5.res, h27, m1]

/-! ### What the routine keeps -/

macro "rng" : tactic => `(tactic| simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true])

/-- A range that leaves the inputs alone. -/
def Free (r : Nat × Nat) : Prop := 0x20 ≤ r.1 ∧ r.2 ≤ RO_MS ∧ (r.2 ≤ 0x10e0 ∨ 0x1120 ≤ r.1) ∧ (r.2 ≤ 0x1400 ∨ 0x1578 ≤ r.1) ∧ (r.2 ≤ 0x10000 ∨ 0x58000 ≤ r.1)

structure Inp (s : MachineState) (seed : BitVec 128) (gd : GoodDigest) : Prop where
  ro : RodataAt s
  ms : MsTabs s
  gd : DigestInMem s gd
  seed : SkSeedInMem s seed
  dp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)

theorem fr {rs : List (Nat × Nat)} {s t : MachineState} (hm : MemEqOutside rs s t) {a : Nat} (ha : a < 2 ^ 64) (hr : ∀ rng ∈ rs, a < rng.1 ∨ rng.2 ≤ a) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := hm _ fun r h => by rw [bv_ofNat_toNat_of_lt ha]; exact hr r h

theorem Inp.frame {s t : MachineState} {seed : BitVec 128} {gd : GoodDigest} {rs : List (Nat × Nat)} (h : Inp s seed gd)
    (hm : MemEqOutside rs s t) (hr : ∀ rng ∈ rs, Free rng) : Inp t seed gd := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hS : RO_MS = 0xffe7f0 := rfl
  have k1 : ∀ n : Nat, 0x10e0 ≤ n → n < 0x1120 → t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
    fr hm (by omega) fun r hrm => by have := (hr r hrm).2.2.1; omega
  have k2 : ∀ n : Nat, 0x1400 ≤ n → n < 0x1578 → t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
    fr hm (by omega) fun r hrm => by have := (hr r hrm).2.2.2.1; omega
  have e : ∀ (b a : Nat), (BitVec.ofNat 64 b : Word) + BitVec.ofNat 64 a = BitVec.ofNat 64 (b + a) := fun _ _ => (BitVec.ofNat_add ..).symm
  refine ⟨fun i hi => (fr hm (by omega) fun r hrm => ?_).trans (h.ro i hi), fun k hk i hi => ?_, ?_, ⟨?_, ?_⟩, fun l hl k hk x hx => ?_⟩
  · have := (hr r hrm).2.1; omega
  · rw [← h.ms k hk i hi, e]
    exact fr hm (by omega) fun r hrm => by have := (hr r hrm).2.1; omega
  · refine ⟨(k1 0x10e0 (by decide) (by decide)).trans h.gd.pos, fun l hl => ?_, (k1 0x1110 (by decide) (by decide)).trans h.gd.own0, (k1 0x1118 (by decide) (by decide)).trans h.gd.uLog,
      fun r hr => ?_, fun r hr => ?_, fun r => ?_⟩
    · rw [← h.gd.leaf l hl, ADDR_POS, e]; exact k1 _ (by omega) (by omega)
    · rw [← h.gd.leaves r hr, ADDR_LEAVES, e]; exact k2 _ (by omega) (by omega)
    · rw [← h.gd.owners r hr, ADDR_OWNERS, e]; exact k2 _ (by omega) (by omega)
    · have := r.isLt; rw [← h.gd.words r, ADDR_BGS_RK, e]; exact k2 _ (by omega) (by omega)
  · exact (fr (a := 0x10) hm (by decide) fun r hrm => by have := (hr r hrm).1; omega).trans h.seed.1
  · exact (fr (a := 0x18) hm (by decide) fun r hrm => by have := (hr r hrm).1; omega).trans h.seed.2
  · have hd : dpA l = 0x28000 ∨ dpA l = 0x10000 := by unfold dpA; split <;> simp
    have hV : htV l ≤ 444 := by interval_cases l <;> decide
    rw [← h.dp l hl k hk x hx]
    exact fr hm (by omega) fun r hrm => by have := (hr r hrm).2.2.2.2; omega

/-- The metadata row stays where nothing is written. -/
theorem mv_keep {rs : List (Nat × Nat)} {s t : MachineState} (h : HtS.MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * 0)) 0) (hm : MemEqOutside rs s t)
    (hr : ∀ r ∈ rs, r.2 ≤ RODATA_LO) : HtS.MetaV t (BitVec.ofNat 64 (RODATA_LO + 128 * 0)) 0 := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have k : ∀ n, n < 128 → t.getMem (BitVec.ofNat 64 (RODATA_LO + 128 * 0) + BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 (RODATA_LO + 128 * 0) + BitVec.ofNat 64 n) :=
    fun n hn => by rw [bv_ofNat_add]; exact fr hm (by omega) fun r hrm => by have := hr r hrm; omega
  have k0 := k 0 (by decide)
  rw [BitVec.add_zero] at k0
  exact ⟨k0.trans h.h, (k 8 (by decide)).trans h.n, (k 16 (by decide)).trans h.off, (k 24 (by decide)).trans h.L, (k 32 (by decide)).trans h.w, (k 48 (by decide)).trans h.T,
    (k 56 (by decide)).trans h.cap, (k 64 (by decide)).trans h.lim, (k 72 (by decide)).trans h.N0, (k 80 (by decide)).trans h.N1, (k 88 (by decide)).trans h.ba,
    (k 104 (by decide)).trans h.deep, (k 112 (by decide)).trans h.chn⟩

theorem sbind {image : Image} {s : MachineState} {α β : Type} {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β} {m₁ m₂ m : Nat}
    {P : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop} (h : SimRun image s p m₁ P)
    (hf : ∀ t a c, P t a c → SimRun image t (f a) m₂ (fun u b c' => Q u b (c.add c'))) (hm : m₁ + m₂ ≤ m) : SimRun image s (p >>= f) m Q :=
  (h.bind fun t a c hp _ => hf t a c hp).conseq hm (by rintro _ _ _ ⟨_, _, _, _, _, _, h, _, rfl⟩ _; exact h)

/-- Registers that the routine changes before `bgs_sign`, with those that it restores. -/
def Lc : List Reg := callerClob ++ [.x2, .x20, .x21, .x22, .x27]

theorem sib0_eq (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) :
    (do let s0 ← sibM seed t3 gd.pos 0; let f ← ftsOfferU fullUP seed gd s0.nd; pure (s0, f)) =
      (coefsM seed 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0 / 4) >>= fun co => htLeafM 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0 ^^^ 1) co [] >>= fun x =>
        (fun f => ((⟨gd.pos.leafAt 0 ^^^ 1, co, x.1⟩ : Pre), f)) <$> ftsOfferU fullUP seed gd x.1) := by
  simp only [sibM, if_neg (show (0 : Nat) ≠ 3 by decide), bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def]

theorem pre0_spec (BG : BgsSpec) : Pre0Spec := by
  intro s seed t3 gd hpc h3 h4 hro hms hgd hseed hdp hsp hspR
  obtain ⟨sp8, splo, sphi⟩ := hsp
  have hB : MS_TAB_END = 14495744 := rfl
  have hS : RO_MS = 0xffe7f0 := rfl
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hA : ADDR_UB = 0x4900 := rfl
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨F, hF⟩ : ∃ F, F + 112 = (s.getReg .x2).toNat := ⟨_, Nat.sub_add_cancel (by omega)⟩
  have h2 : s.getReg .x2 = BitVec.ofNat 64 (F + 112) := BitVec.eq_of_toNat_eq (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hF.symm)
  have hF8 : F % 8 = 0 := by omega
  have I0 : Inp s seed gd := ⟨hro, hms, hgd, hseed, hdp⟩
  have hlf : gd.pos.leafAt 0 < 512 := gd.pos.lf0.isLt
  have hxN : gd.pos.leafAt 0 ^^^ 1 < htN 0 := Nat.xor_lt_two_pow (n := 9) hlf (by decide)
  -- the frame and the arguments of `hs_coefs`
  obtain ⟨u1, s1, p1, x0, r1, m1, hsav⟩ := q01_run hpc hF8 (by omega) h2
  have I1 : Inp u1 seed gd := I0.frame m1 (by rng; unfold Free; simp only; omega)
  obtain ⟨u2, s2, p2, a1, a20, a27, a21, a22, a14, r2, m2⟩ := q2_run p1 ((r1 .x3 (by decide)).trans h3) I1.ro I1.gd
  have mv2 : HtS.MetaV u2 (BitVec.ofNat 64 (RODATA_LO + 128 * 0)) 0 := HtS.metaV (by decide) ((I1.frame (rs := []) (fun a _ => m2 a) (by simp)).ro.meta (by decide))
  obtain ⟨u3, s3, p3, b10, b11, b12, b13, r3, m3⟩ := b8_run p2 (by decide) (by omega) a20 a21 a22 a27 mv2
  have x2u3 : (u3.getReg .x2).toNat = F := by rw [r3 _ (by decide), r2 _ (by decide), x0, bv_ofNat_toNat_of_lt (by omega)]
  have I3 : Inp u3 seed gd := (I1.frame (rs := []) (fun a _ => (m3 a).trans (m2 a)) (by simp))
  have C := coefs_spec HtS.fieldSG u3 p3 seed 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0 / 4) 0x4700#64 (by decide)
    (by have : htN 0 = 512 := rfl; unfold nGrps; omega) (Or.inr (Or.inr rfl)) (by unfold StackOK; rw [x2u3]; omega) I3.seed b10 b11 b12 b13 ((r3 _ (by decide)).trans a14)
  generalize hM4 : msCyc 4 = X_M4 at *
  generalize hP4 : PC * mTop 4 = X_P4 at *
  rw [sib0_eq]
  refine HtS.srun ((s1.trans s2).trans s3) (m := 32000 + (11 + 39000 + (700 + (90000000 + X_M4 + X_P4 + BG_BL + 17)))) (sbind C ?_ le_rfl)
    (by unfold PRE_CYC PRE_BL; omega)
  rintro v1 co c1 ⟨⟨pv1, rv1, mv1⟩, hco, -, k1⟩
  rw [r3 _ (by decide), a1, ret_pP (by decide)] at pv1
  rw [stk, x2u3, show (0x4700#64 : Word).toNat = 0x4700 from rfl] at mv1
  have g20 : v1.getReg .x20 = BitVec.ofNat 64 0 := (rv1 _ (by decide)).trans ((r3 _ (by decide)).trans a20)
  have g21 : v1.getReg .x21 = BitVec.ofNat 64 (htTree 0 gd.pos.nat) := (rv1 _ (by decide)).trans ((r3 _ (by decide)).trans a21)
  have g22 : v1.getReg .x22 = BitVec.ofNat 64 (gd.pos.leafAt 0) := (rv1 _ (by decide)).trans ((r3 _ (by decide)).trans a22)
  have g27 : v1.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * 0) := (rv1 _ (by decide)).trans ((r3 _ (by decide)).trans a27)
  have x2v1 : (v1.getReg .x2).toNat = F := by rw [rv1 _ (by decide), x2u3]
  have mvv1 := mv_keep (mv_keep (rs := []) mv2 (fun a _ => m3 a) (by simp)) mv1 (by rng; omega)
  obtain ⟨v2, s4, p4, c1x, c10, c11, c12, c13, c14, c15, c16, r4, m4⟩ := q3_run pv1 (by omega) g20 g21 g22 g27 mvv1
  have x2v2 : (v2.getReg .x2).toNat = F := by rw [r4 _ (by decide), x2v1]
  have L := htLeaf_spec treeAt_SG v2 p4 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0 ^^^ 1) co [] 0x4700#64 0 (by decide) hxN (Or.inr (Or.inr rfl))
    (coef_frame (a := 0x4700) (rs := []) (fun a _ => m4 a) hco (by decide) (by simp)) (fun c => by simp only [List.getD_eq_getElem?_getD, List.getElem?_nil, Option.getD_none]; decide)
    (Or.inl rfl) (by unfold StackOK; rw [x2v2]; omega) c10 c11 c12 c13 c14 c15 c16
  refine HtS.srun s4 (m := 39000 + (700 + (90000000 + X_M4 + X_P4 + BG_BL + 17))) (sbind L ?_ le_rfl) (by omega)
  rintro v3 ⟨nd, mid⟩ c2 ⟨⟨pv3, rv3, mv3⟩, hn3, hm3, -, k2⟩
  rw [c1x, ret_pP (by decide)] at pv3
  simp only [if_true, stk, x2v2] at mv3
  have x2v3 : v3.getReg .x2 = BitVec.ofNat 64 F := by rw [rv3 _ (by decide), r4 _ (by decide), rv1 _ (by decide), r3 _ (by decide), r2 _ (by decide), x0]
  have mvv3 := mv_keep (mv_keep (rs := []) mvv1 (fun a _ => m4 a) (by simp)) mv3 (by rng; omega)
  have h3v3 : v3.getReg .x3 = 0x1000#64 := (rv3 .x3 (by decide)).trans ((r4 .x3 (by decide)).trans ((rv1 .x3 (by decide)).trans ((r3 .x3 (by decide)).trans ((r2 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans h3)))))
  obtain ⟨v4, s5, p5, n5, r5, m5⟩ := q4_run pv3 h3v3 hn3
  obtain ⟨v5, s6, p6, d1, d12, r6, m6⟩ := q5_run p5 ((r5 _ (by decide)).trans ((rv3 _ (by decide)).trans ((r4 _ (by decide)).trans g27)))
    (mv_keep mvv3 m5 (by rng; omega))
  have hn : InMerkle nd := hm3
  obtain ⟨v6, k, cy, hk, hcy, s7, p7, e10, e11, e12, r7, m7⟩ := S2795.Machine.LeafMathSpecs.divmod128_64_spec codeAt_SG_divmod_128_64 v5 p6 (nodeLo0 nd) (nodeLo1 nd)
    (htCarryT 0) (by decide) (by decide) ((r6 _ (by decide)).trans ((r5 _ (by decide)).trans hn3.1)) ((r6 _ (by decide)).trans ((r5 _ (by decide)).trans hn3.2.1)) d12
  rw [d1, ret_pP (by decide)] at p7
  rw [node_val hn] at e12
  have q20 : v6.getReg .x20 = BitVec.ofNat 64 0 :=
    (r7 _ (by decide)).trans ((r6 _ (by decide)).trans ((r5 _ (by decide)).trans ((rv3 _ (by decide)).trans ((r4 _ (by decide)).trans g20))))
  have q21 : v6.getReg .x21 = BitVec.ofNat 64 (htTree 0 gd.pos.nat) :=
    (r7 _ (by decide)).trans ((r6 _ (by decide)).trans ((r5 _ (by decide)).trans ((rv3 _ (by decide)).trans ((r4 _ (by decide)).trans g21))))
  have q22 : v6.getReg .x22 = BitVec.ofNat 64 (gd.pos.leafAt 0) :=
    (r7 _ (by decide)).trans ((r6 _ (by decide)).trans ((r5 _ (by decide)).trans ((rv3 _ (by decide)).trans ((r4 _ (by decide)).trans g22))))
  have q27 : v6.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * 0) :=
    (r7 _ (by decide)).trans ((r6 _ (by decide)).trans ((r5 _ (by decide)).trans ((rv3 _ (by decide)).trans ((r4 _ (by decide)).trans g27))))
  have q2 : v6.getReg .x2 = BitVec.ofNat 64 F := (r7 _ (by decide)).trans ((r6 _ (by decide)).trans ((r5 _ (by decide)).trans x2v3))
  have mvv6 := mv_keep (rs := []) (mv_keep mvv3 m5 (by rng; omega)) (fun a _ => (m7 a).trans (m6 a)) (by simp)
  obtain ⟨v8, s8, p8, o0, o8, o48, o56, o96, o104, o112, o120, o144, r8, m8⟩ := q67_run (cr := (auth0Strip 0 nd).2) p7 (by omega) q20 q21 q22 e12 q27 mvv6
  obtain ⟨v9, s10, p10, v9r1, r10, m10⟩ := q8_run p8
  have x2v9 : v9.getReg .x2 = BitVec.ofNat 64 F := (r10 _ (by decide)).trans ((r8 _ (by decide)).trans q2)
  have x2v9N : (v9.getReg .x2).toNat = F := by rw [x2v9, bv_ofNat_toNat_of_lt (by omega)]
  -- memory
  have MW : MemEqOutside [(0x1000, 0x1060), (0x1360, 0x1378), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4700, 0x4828), (ADDR_UB, ADDR_UB + 152), (F - 160, F)] u1 v8 :=
    fun a ha => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [m8 a (by rng; omega), m7, m6, m5 a (by rng; omega), mv3 a (by rng; omega), m4, mv1 a (by rng; omega), m3, m2]
  have MS : MemEqOutside [(0x1000, 0x1060), (0x1360, 0x1378), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4700, 0x4828), (ADDR_UB, ADDR_UB + 152), (F - 160, F + 112)] s v9 :=
    fun a ha => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [m10, MW a (by rng; omega), m1 a (by rng; omega)]
  have I9 : Inp v9 seed gd := I0.frame MS (by rng; unfold Free; simp only; omega)
  have UB : UBFAt v9 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) (auth0Strip 0 nd).2 (BitVec.ofNat 64 (RODATA_LO + 128 * 0)) :=
    ⟨(m10 _).trans o0, (m10 _).trans o8, (m10 _).trans o48, (m10 _).trans o56, (m10 _).trans o96,
      (m10 _).trans o104, (m10 _).trans o112, (m10 _).trans o120, (m10 _).trans o144⟩
  have UP : Up0At v9 (BitVec.ofNat 64 (RODATA_LO + 128 * 0)) :=
    ⟨I9.ro.meta (by decide), by rw [bv_ofNat_toNat_of_lt (by omega)]; omega, by rw [x2v9N, bv_ofNat_toNat_of_lt (by omega)]; omega,
      by rw [bv_ofNat_toNat_of_lt (by omega)]; omega, I9.dp 0 (by decide)⟩
  have RL : RegsPreserved Lc s v9 := by
    have e : ∀ {c : List Reg} {a b : MachineState}, RegsPreserved c a b → (∀ r ∈ c, r ∈ Lc) → RegsPreserved Lc a b := fun h hc => h.mono hc
    refine (e r1 (by decide)).trans ((e r2 (by decide)).trans ((e r3 (by decide)).trans ((e rv1 (by decide)).trans ((e r4 (by decide)).trans
      ((e rv3 (by decide)).trans ((e r5 (by decide)).trans ((e r6 (by decide)).trans ((e r7 (by decide)).trans ((e r8 (by decide)).trans (e r10 (by decide))
      (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h))
      (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h))
      (fun _ h => h) (fun _ h => h)
  have B := BG v9 seed gd nd (BitVec.ofNat 64 (RODATA_LO + 128 * 0)) p10 ((RL .x3 (by decide)).trans h3) ((RL .x4 (by decide)).trans h4) I9.ro I9.ms I9.gd I9.seed UB UP
    ⟨by rw [x2v9N]; omega, by rw [x2v9N]; omega, by rw [x2v9N]; omega⟩ (by rw [x2v9N]; omega)
  rw [hM4, hP4] at B
  have MC : MemEqOutside [(4096, 4192), (0x1600, 0x1780), (0x3600, 0x38d0), (F - 160, F), (4960, 4984), (ADDR_UB, ADDR_UB + 152)] v1 v8 := fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m8 a (by rng; omega), m7, m6, m5 a (by rng; omega), mv3 a (by rng; omega), m4]
  have M4 : MemEqOutside [(ADDR_UB, ADDR_UB + 152)] v4 v8 := fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m8 a (by rng; omega), m7, m6]
  have hs : slotA 0 = 0x2000 ∧ slotA 47 = 0x2000 + 32 * 47 := ⟨rfl, rfl⟩
  have hu : mnodeA 0 = 0x30a0 ∧ mnodeA gd.pos.uLog = 0x30a0 + 32 * gd.pos.uLog := ⟨rfl, rfl⟩
  have hU : gd.pos.uLog ≤ 6 := by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> omega
  have hMS : MS_STATE = 0x110000 := rfl
  refine HtS.srun ((((s5.trans s6).trans s7).trans s8).trans s10) (m := 90000000 + X_M4 + X_P4 + BG_BL + 17)
    (((B.map (fun f => ((⟨gd.pos.leafAt 0 ^^^ 1, co, nd⟩ : Pre), f))).then_steps_var (M := 17) ?_)) (by omega)
  rintro t r c ⟨f, ⟨⟨pt, rt, mt⟩, kt, hv⟩, rfl⟩ _
  have tpc : t.pc = pP 20 := by rw [pt, v9r1]; exact ret_pP (by decide)
  have tx2 : t.getReg .x2 = BitVec.ofNat 64 F := (rt .x2 (by decide)).trans x2v9
  have tF : ∀ a : Word, (∀ rng ∈ [(0x1000, 0x1060), (0x1240, 0x1310), (0x1a40, 0x1a48), (slotA 0, slotA 47), (mnodeA 0, mnodeA gd.pos.uLog), (0x4500, 0x4540),
      (ADDR_UB, ADDR_UB + 0xb8), (0x5c200, 0x5c600), (0xa0000, 0xb0000), (MS_STATE, MS_TAB_END), (F - 272, F)], a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) →
      t.getMem a = v9.getMem a := fun a ha => mt a (by simp only [stk, x2v9N]; exact ha)
  have tsav : ∀ i, i < 13 → t.getMem (BitVec.ofNat 64 (F + (96 - 8 * i))) = s.getReg (SgSave.saveReg i) := fun i hi => by
    rw [tF _ (by rng; rw [bv_ofNat_toNat_of_lt (by omega)]; omega), m10, fr MW (by omega) (by rng; omega), hsav i hi]
  obtain ⟨w, sw, pw, wx2, wsav, wr, wm⟩ := q9_run tpc hF8 (by omega) tx2 tsav
  refine ⟨17, 17, w, le_rfl, sw, ⟨pw, fun r' hr' => ?_, fun a ha => ?_⟩, ?_, rfl, hn, ?_, ?_, ?_⟩
  · by_cases hx : r' ∈ [Reg.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | h
      · exact wx2.trans h2.symm
      · exact wsav r' (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.inr h)
    · rw [wr r' (by revert hr' hx; cases r' <;> decide), rt r' hr', RL r' (by revert hr' hx; cases r' <;> decide)]
  · simp only [stk, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [wm, tF a (by rng; omega), MS a (by rng; omega)]
  · exact HtS.cost_mono (HtS.cost_pre (HtS.cost_add k1 (HtS.cost_pre (HtS.cost_add k2 (HtS.cost_pre (HtS.cost_add kt (show Cost ⟨17, 17, 0, 0⟩ 17 0 from ⟨by decide, by decide⟩)))))))
      (by unfold PRE_CYC; omega) (by unfold PRE_BL; omega)
  · have n8 : NodeAt v8 (BitVec.ofNat 64 0x1360) nd := HtS.node_frame M4 n5 (by omega) (by rng; omega)
    exact HtS.node_frame (rs := []) (fun a _ => wm a) (HtS.node_frame (fun a ha => tF a ha) (HtS.node_frame (rs := []) (fun a _ => m10 a) n8 (by omega) (by simp)) (by omega) (by rng; omega)) (by omega) (by simp)
  · exact coef_frame (a := 0x4700) (rs := []) (fun a _ => wm a) (coef_frame (a := 0x4700) (fun a ha => tF a ha)
      (coef_frame (a := 0x4700) (rs := []) (fun a _ => m10 a) (coef_frame (a := 0x4700) MC hco (by decide) (by rng; omega)) (by decide) (by simp)) (by decide) (by rng; omega)) (by decide) (by simp)
  · cases f with
    | none => exact (wr .x16 (by decide)).trans hv
    | some p =>
      obtain ⟨h16, hN1, hN2, hFts, hWd, hI1, hI2⟩ := hv
      refine ⟨(wr .x16 (by decide)).trans h16,
        ⟨(wr .x10 (by decide)).trans hN1.1, (wr .x11 (by decide)).trans hN1.2.1, (wr .x12 (by decide)).trans hN1.2.2⟩,
        ⟨(wr .x13 (by decide)).trans hN2.1, (wr .x14 (by decide)).trans hN2.2.1, (wr .x15 (by decide)).trans hN2.2.2⟩,
        ⟨HtS.node_frame (rs := []) (fun a _ => wm a) hFts.guard (by decide) (by simp),
         fun i hi => HtS.node_frame (rs := []) (fun a _ => wm a) (hFts.edges i hi) (by unfold slotA; omega) (by simp),
         fun k hk => HtS.node_frame (rs := []) (fun a _ => wm a) (hFts.path k hk) (by unfold mnodeA; omega) (by simp),
         (wm _).trans hFts.nonce⟩,
        fun i hi => (wm _).trans (hWd i hi), hI1, hI2⟩

end ShrincsGolfCandidate.S2769.Machine.Pre0P
