import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldPoly

/-! # Lane F, part 2: the long division loops of `coefs` -/

namespace ShrincsGolfCandidate.S2769.Machine.FieldRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-! ### Arithmetic -/

/-- One limb as two half limbs. -/
theorem half_math (r w : Nat) : (r * 2 ^ 64 + w) % P_F = ((r * 2 ^ 32 + w / 2 ^ 32) % P_F * 2 ^ 32 + w % 2 ^ 32) % P_F ∧
    (r * 2 ^ 64 + w) / P_F = (r * 2 ^ 32 + w / 2 ^ 32) / P_F * 2 ^ 32 + ((r * 2 ^ 32 + w / 2 ^ 32) % P_F * 2 ^ 32 + w % 2 ^ 32) / P_F := by
  have hP : 0 < P_F := by norm_num [P_F]
  have e : r * 2 ^ 64 + w = (r * 2 ^ 32 + w / 2 ^ 32) % P_F * 2 ^ 32 + w % 2 ^ 32 + P_F * ((r * 2 ^ 32 + w / 2 ^ 32) / P_F * 2 ^ 32) := by
    have h1 := Nat.div_add_mod (r * 2 ^ 32 + w / 2 ^ 32) P_F
    have h2 := Nat.div_add_mod w (2 ^ 32)
    generalize (r * 2 ^ 32 + w / 2 ^ 32) / P_F = a at *
    generalize (r * 2 ^ 32 + w / 2 ^ 32) % P_F = c at *
    rw [← Nat.mul_assoc]
    generalize P_F * a = d at *
    omega
  constructor
  · conv_lhs => rw [e, Nat.add_mul_mod_self_left]
  · conv_lhs => rw [e, Nat.add_mul_div_left _ _ hP, Nat.add_comm]

theorem half_lt {r c : Nat} (hr : r < P_F) (hc : c < 2 ^ 32) : (r * 2 ^ 32 + c) / P_F < 2 ^ 32 :=
  Nat.div_lt_of_lt_mul (by simp only [P_F] at *; omega)

/-- One limb of a long division of `Y` by `P_F`. -/
theorem limb_math (Y : Nat) : (Y / 2 ^ 64 % P_F * 2 ^ 64 + Y % 2 ^ 64) % P_F = Y % P_F ∧
    BitVec.ofNat 64 ((Y / 2 ^ 64 % P_F * 2 ^ 64 + Y % 2 ^ 64) / P_F) = BitVec.ofNat 64 (Y / P_F) := by
  have hP : 0 < P_F := by norm_num [P_F]
  have e : Y = Y / 2 ^ 64 % P_F * 2 ^ 64 + Y % 2 ^ 64 + P_F * (Y / 2 ^ 64 / P_F * 2 ^ 64) := by
    have h1 := Nat.div_add_mod (Y / 2 ^ 64) P_F
    generalize Y / 2 ^ 64 / P_F = a at *
    generalize Y / 2 ^ 64 % P_F = c at *
    rw [← Nat.mul_assoc]
    generalize P_F * a = d at *
    omega
  constructor
  · conv_rhs => rw [e, Nat.add_mul_mod_self_left]
  · conv_rhs => rw [e, Nat.add_mul_div_left _ _ hP]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mul_mod_self_right]

/-! ### One limb (generic over KG and SG, using `lwu`/`sw`) -/

private def cfL1 : List (BitVec 32) := divL1C
private def cfL2 : List (BitVec 32) := divL2C
private def cfL3 : List (BitVec 32) := divL3C
shrincs_block cfSymL1 := symRun {} cfL1 0x1000#64 10
shrincs_block cfSymL2 := symRun {} cfL2 0x1000#64 10
shrincs_block cfSymL3 := symRun {} cfL3 0x1000#64 10
private theorem cfInd1 : allPcIndep cfL1 = true := rfl
private theorem cfInd2 : allPcIndep cfL2 = true := rfl
private theorem cfInd3 : allPcIndep cfL3 = true := rfl

/-- Registers changed by one limb (`x22` and `x23` are no longer touched). -/
def limbClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x17, .x21, .x28, .x29, .x30, .x31]

theorem lwu4_ofNat {w : Nat} (hw : w < 2 ^ 64) : (UnOp.ld .wu 4).eval (BitVec.ofNat 64 w) = BitVec.ofNat 64 (w / 2 ^ 32) := by
  unfold UnOp.eval LoadKind.fromWord extractWord32
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

private theorem mask32_tb : ∀ k < 64, Nat.testBit 4294967295 k = decide (k < 32) := by decide

theorem lwu0_replace_hi {w q : Nat} :
    (UnOp.ld .wu 0).eval (replaceWord32 (BitVec.ofNat 64 w) 1 ((BitVec.ofNat 64 q).truncate 32)) = BitVec.ofNat 64 (w % 2 ^ 32) := by
  unfold UnOp.eval LoadKind.fromWord extractWord32 replaceWord32
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · rw [Nat.testBit_mod_two_pow]; simp [h32, hi]
  · rw [Nat.testBit_mod_two_pow]; simp [h32]

theorem replace_lo_hi {w q1 q0 : Nat} (hq0 : q0 < 2 ^ 32) :
    replaceWord32 (replaceWord32 (BitVec.ofNat 64 w) 1 ((BitVec.ofNat 64 q1).truncate 32)) 0 ((BitVec.ofNat 64 q0).truncate 32) =
      BitVec.ofNat 64 (q1 * 2 ^ 32 + q0) := by
  unfold replaceWord32
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.one_mul, Nat.zero_mul, Nat.sub_zero,
    Nat.not_lt_zero, decide_false, Bool.not_false]
  rw [mask32_tb i hi]
  by_cases h32 : i < 32
  · simp only [h32, decide_true, Bool.not_true, Bool.and_false, Bool.false_or, Bool.true_and]
    rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt hq0, Nat.testBit_or, Nat.testBit_two_pow_mul]
    simp [show ¬ (32 ≤ i) by omega]
  · have hge : 32 ≤ i := by omega
    have hlt : i - 32 < 64 := by omega
    have hlt32 : i - 32 < 32 := by omega
    rw [mask32_tb (i - 32) hlt]
    simp only [h32, hlt32, hlt, decide_false, decide_true, Bool.false_and, Bool.or_false, Bool.not_false,
      Bool.and_true, Bool.not_true, Bool.and_false, Bool.false_or, Bool.true_and]
    rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt hq0, Nat.testBit_or, Nat.testBit_two_pow_mul,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hq0 (Nat.pow_le_pow_right (by decide) hge))]
    simp [hge]

theorem small_regs {s : MachineState} {a b c : Reg} {x : Nat} (hx : x < 2 ^ 32) (ha : s.getReg a = BitVec.ofNat 64 x) (hb : s.getReg b = 0#64)
    (hc : s.getReg c = 0#64) : NatRegs s a b c x := by
  refine ⟨ha, ?_, ?_⟩
  · rw [hb, Nat.div_eq_of_lt (by omega)]
  · rw [hc, Nat.div_eq_of_lt (by omega)]

theorem small_lt {c : Nat} (h : c < 2 ^ 32) : c < P_F := lt_trans h (by norm_num [P_F])

/-- Code of the long-division loop at `p_div` (`21` words: `divInitC`, `divL1C`, `jal1`, `divL2C`, `jal2`, `divL3C`, `divStoreC`). -/
structure DivAt (image : Image) (b p : Word) : Prop where
  hp4 : p.toNat % 4 = 0
  init : CodeAt image p divInitC
  l1 : CodeAt image (p + BitVec.ofNat 64 (4 * 8)) divL1C
  c1 : CallAt image (p + BitVec.ofNat 64 (4 * 9)) b
  l2 : CodeAt image (p + BitVec.ofNat 64 (4 * 10)) divL2C
  c2 : CallAt image (p + BitVec.ofNat 64 (4 * 12)) b
  l3 : CodeAt image (p + BitVec.ofNat 64 (4 * 13)) divL3C
  st : CodeAt image (p + BitVec.ofNat 64 (4 * 16)) divStoreC

theorem cf_limb {image : Image} {b p : Word} (hm : CodeAt image b mulmodC) (hc : DivAt image b p)
    (r w j : Nat) (hr : r < P_F) (hw : w < 2 ^ 64) (hj : j < 20) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 8))
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j)) (h18 : s.getReg .x18 = 0x4000#64) (h13 : s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32))
    (h15 : s.getReg .x15 = 0#64) (h16 : s.getReg .x16 = 0#64) (hA : NatRegs s .x10 .x11 .x12 r)
    (hn : s.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 w) :
    ∃ t, Steps image s 100 142 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if j = 0 then 16 else 8) ∧ RegsPreserved limbClob s t ∧
      t.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 ((r * 2 ^ 64 + w) / P_F) ∧
      (∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t.getMem m = s.getMem m) ∧ (∀ i, j = i + 1 → t.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * i)) ∧
      NatRegs t .x10 .x11 .x12 ((r * 2 ^ 64 + w) % P_F) := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hAl : (BitVec.ofNat 64 (0x4000 + 8 * j)).toNat % 8 = 0 := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have hAv0 : accessValid (BitVec.ofNat 64 (0x4000 + 8 * j)) 4 = true := accessValid_of_nat _ 4 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hAv4 : accessValid (BitVec.ofNat 64 (0x4000 + 8 * j) + 4#64) 4 = true := by
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]
    exact accessValid_of_nat _ 4 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hhi : w / 2 ^ 32 < 2 ^ 32 := by omega
  have hlo : w % 2 ^ 32 < 2 ^ 32 := by omega
  have hP : 0 < P_F := by norm_num [P_F]
  -- high half: lwu x14, 4(x21)
  have s1 := symRun_reloc cfSymL1 cfInd1 hc.l1 s hpc (by
    simp only [Result.obligs, cfSymL1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h21, BitVec.add_zero]; exact ⟨hAl, hAv4⟩)
  generalize hq1 : cfSymL1.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 8) - 0x1000#64) = q1 at *
  have r1 : RegsPreserved [.x14] s (cfSymL1.res.st.toState s q1) := SymState.regsPreserved rfl s _
  have m1 := SymState.memEq_of_nil (st := cfSymL1.res.st) rfl s q1
  have v1 : (cfSymL1.res.st.toState s q1).getReg .x14 = BitVec.ofNat 64 (w / 2 ^ 32) := by
    simp only [SymState.toState_getReg, cfSymL1.res, RegFile.get, E.eval, h21, hn, BitVec.add_zero]
    exact lwu4_ofNat hw
  have p1 : (cfSymL1.res.st.toState s q1).pc = p + BitVec.ofNat 64 (4 * 9) := hq1.symm.trans (bv_reloc_off p _ _ _ (by simp [cfSymL1.res, E.eval]))
  generalize cfSymL1.res.st.toState s q1 = t1 at *
  obtain ⟨wJ1, offJ1, hcJ1, hdJ1, htJ1⟩ := hc.c1
  have hf1 : fetch image t1 = some (.base (.JAL .x1 offJ1)) := by
    rw [CodeAt.fetch_at hcJ1 0 wJ1 rfl t1 (p1.trans (BitVec.add_zero _).symm), hdJ1]
  obtain ⟨t2, s2, p2, r2, m2, v2, u2⟩ := mmCall hm hf1 (by rw [p1]; exact htJ1)
    (by rw [p1, BitVec.add_assoc]; exact ret_align hc.hp4 10) r (2 ^ 32) (w / 2 ^ 32) hr le_rfl (small_lt hhi) (fun _ => hhi)
    ⟨(r1 _ (by decide)).trans hA.1, (r1 _ (by decide)).trans hA.2.1, (r1 _ (by decide)).trans hA.2.2⟩ ((r1 _ (by decide)).trans h13)
    (small_regs hhi v1 ((r1 _ (by decide)).trans h15) ((r1 _ (by decide)).trans h16))
  rw [p1, BitVec.add_assoc] at p2
  have t2_21 : t2.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j) := (r2 .x21 (by decide)).trans ((r1 .x21 (by decide)).trans h21)
  have t2_mem : t2.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 w := (m2 _).trans ((m1 _).trans hn)
  -- sw x17, 4(x21); lwu x14, 0(x21)
  have s3 := symRun_reloc cfSymL2 cfInd2 hc.l2 t2 p2 (by
    simp only [Result.obligs, cfSymL2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, t2_21, BitVec.add_zero]
    exact ⟨hAv0, hAl, hAv4⟩)
  generalize hq3 : cfSymL2.res.pc.eval t2 + (p + BitVec.ofNat 64 (4 * 10) - 0x1000#64) = q3 at *
  have r3 : RegsPreserved [.x14] t2 (cfSymL2.res.st.toState t2 q3) := SymState.regsPreserved rfl t2 _
  have v3 : (cfSymL2.res.st.toState t2 q3).getReg .x14 = BitVec.ofNat 64 (w % 2 ^ 32) := by
    simp only [SymState.toState_getReg, cfSymL2.res, RegFile.get, E.eval, t2_21, t2_mem, u2]
    exact lwu0_replace_hi
  have m3_eq : (cfSymL2.res.st.toState t2 q3).getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) =
      replaceWord32 (BitVec.ofNat 64 w) 1 ((BitVec.ofNat 64 ((r * 2 ^ 32 + w / 2 ^ 32) / P_F)).truncate 32) := by
    simp only [SymState.toState_getMem, cfSymL2.res, memEval, Addr.eval, E.eval, t2_21, t2_mem, u2, BitVec.add_zero, if_true]; rfl
  have m3_ne : ∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → (cfSymL2.res.st.toState t2 q3).getMem m = t2.getMem m := fun m hm => by
    simp only [SymState.toState_getMem, cfSymL2.res, memEval, Addr.eval, E.eval, t2_21, BitVec.add_zero, if_neg hm]
  have p3 : (cfSymL2.res.st.toState t2 q3).pc = p + BitVec.ofNat 64 (4 * 12) := hq3.symm.trans (bv_reloc_off p _ _ _ (by simp [cfSymL2.res, E.eval]))
  generalize cfSymL2.res.st.toState t2 q3 = t3 at *
  obtain ⟨wJ2, offJ2, hcJ2, hdJ2, htJ2⟩ := hc.c2
  have hf2 : fetch image t3 = some (.base (.JAL .x1 offJ2)) := by
    rw [CodeAt.fetch_at hcJ2 0 wJ2 rfl t3 (p3.trans (BitVec.add_zero _).symm), hdJ2]
  have r13 : RegsPreserved limbClob s t3 := (r1.trans r2 (c := limbClob) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)
  obtain ⟨t4, s4, p4, r4, m4, v4, u4⟩ := mmCall hm hf2 (by rw [p3]; exact htJ2)
    (by rw [p3, BitVec.add_assoc]; exact ret_align hc.hp4 13) _ (2 ^ 32) (w % 2 ^ 32) (Nat.mod_lt _ hP) le_rfl (small_lt hlo) (fun _ => hlo)
    ⟨(r3 _ (by decide)).trans v2.1, (r3 _ (by decide)).trans v2.2.1, (r3 _ (by decide)).trans v2.2.2⟩ ((r13 _ (by decide)).trans h13)
    (small_regs hlo v3 ((r13 _ (by decide)).trans h15) ((r13 _ (by decide)).trans h16))
  rw [p3, BitVec.add_assoc] at p4
  have r14 : RegsPreserved limbClob s t4 := r13.trans r4 (fun _ h => h) (by decide)
  have e21 : t4.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j) := by rw [r4 _ (by decide), r3 _ (by decide), t2_21]
  have e18 := (r14 .x18 (by decide)).trans h18
  rw [← (half_math r w).1] at v4
  -- sw x17, 0(x21); addi x21, -8; bgeu x21, x18
  have s5 := symRun_reloc cfSymL3 cfInd3 hc.l3 t4 p4 (by
    simp only [Result.obligs, cfSymL3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e21, BitVec.add_zero]; exact ⟨hAl, hAv0⟩)
  have eg : (BitVec.ofNat 64 (0x4000 + 8 * j) + 18446744073709551608#64).toNat = 0x4000 + 8 * j - 8 := by
    simp only [wadd, wof]; omega
  refine ⟨_, ((((s1.trans s2).trans s3).trans s4).trans s5).of_eq rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, cfSymL3.res, E.eval, BinOp.eval, CmpOp.eval, e21, e18, bv_uge_eq, eg, decide_eq_true_eq]
    rw [show (0x4000#64 : Word).toNat = 0x4000 from rfl]
    by_cases h0 : j = 0
    · rw [if_pos h0, if_neg (by omega)]
      exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h0, if_pos (by omega)]
      exact bv_reloc_off p _ _ _ (by decide)
  · exact r14.trans (SymState.regsPreserved (clob := [.x21]) rfl t4 _) (fun _ h => h) (by decide)
  · simp only [SymState.toState_getMem, cfSymL3.res, memEval, Addr.eval, E.eval, e21, u4, BitVec.add_zero, if_true]
    rw [m4, m3_eq, (half_math r w).2]
    exact replace_lo_hi (half_lt (Nat.mod_lt _ hP) hlo)
  · intro m hm
    rw [SymState.toState_getMem, memEval_eq_of_ne, m4, m3_ne m hm, m2, m1]
    intro kv hkv
    simp only [cfSymL3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv
    simpa only [Addr.eval, E.eval, e21, BitVec.add_zero] using hm
  · rintro i rfl
    simp only [SymState.toState_getReg, cfSymL3.res, RegFile.get, E.eval, BinOp.eval, e21]
    apply BitVec.eq_of_toNat_eq
    rw [eg, wof]; omega
  · exact v4

/-! ### One digit -/

/-- The low `n` limbs of `X` at `0x4000`. -/
def Lims (s : MachineState) (n X : Nat) : Prop := ∀ j < n, s.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 (X / 2 ^ (64 * j))

theorem adr_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => h (by
  have := congrArg BitVec.toNat e; rwa [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this)

/-- The limbs `j, ..., 0` of one digit. -/
theorem cf_limbs {image : Image} {b p : Word} (hm : CodeAt image b mulmodC) (hc : DivAt image b p)
    (n X : Nat) (hn : n ≤ 20) : ∀ j < n, ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 8) →
      s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j) → s.getReg .x18 = 0x4000#64 → s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32) →
      s.getReg .x15 = 0#64 → s.getReg .x16 = 0#64 → NatRegs s .x10 .x11 .x12 (X / 2 ^ (64 * (j + 1)) % P_F) → Lims s (j + 1) X →
      ∃ t, Steps image s (100 * (j + 1)) (142 * (j + 1)) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 16) ∧ RegsPreserved limbClob s t ∧
        Lims t (j + 1) (X / P_F) ∧ MemEqOutside [(0x4000, 0x4000 + 8 * (j + 1))] s t ∧ NatRegs t .x10 .x11 .x12 (X % P_F) := by
  have hP : 0 < P_F := by norm_num [P_F]
  -- one turn, with its meaning for `X`
  have key : ∀ j < n, ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 8) →
      s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j) → s.getReg .x18 = 0x4000#64 → s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32) →
      s.getReg .x15 = 0#64 → s.getReg .x16 = 0#64 → NatRegs s .x10 .x11 .x12 (X / 2 ^ (64 * (j + 1)) % P_F) → Lims s (j + 1) X →
      ∃ t, Steps image s 100 142 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if j = 0 then 16 else 8) ∧ RegsPreserved limbClob s t ∧
        t.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 (X / P_F / 2 ^ (64 * j)) ∧
        (∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t.getMem m = s.getMem m) ∧ (∀ i, j = i + 1 → t.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * i)) ∧
        NatRegs t .x10 .x11 .x12 (X / 2 ^ (64 * j) % P_F) := by
    intro j hj s hpc h21 h18 h13 h15 h16 hA hL
    have hY : X / 2 ^ (64 * (j + 1)) = X / 2 ^ (64 * j) / 2 ^ 64 := by rw [Nat.div_div_eq_div_mul, ← pow_add]; rfl
    have hY2 : X / P_F / 2 ^ (64 * j) = X / 2 ^ (64 * j) / P_F := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
    have hl := hL j (by omega)
    rw [hY] at hA
    rw [hY2]
    generalize X / 2 ^ (64 * j) = Y at *
    have hw : BitVec.ofNat 64 Y = BitVec.ofNat 64 (Y % 2 ^ 64) := BitVec.eq_of_toNat_eq (by simp only [wof]; omega)
    obtain ⟨t, st, pt, rt, l1, l2, e, vt⟩ := cf_limb hm hc _ _ j (Nat.mod_lt _ hP) (Nat.mod_lt _ (by decide)) (by omega) s hpc h21 h18 h13 h15 h16 hA (hl.trans hw)
    rw [(limb_math Y).1] at vt
    rw [(limb_math Y).2] at l1
    exact ⟨t, st, pt, rt, l1, l2, e, vt⟩
  intro j
  induction j with
  | zero =>
    intro hj s hpc h21 h18 h13 h15 h16 hA hL
    obtain ⟨t, st, pt, rt, l1, l2, -, vt⟩ := key 0 hj s hpc h21 h18 h13 h15 h16 hA hL
    refine ⟨t, st, pt, rt, fun i hi => ?_, fun m hm => l2 m ?_, by simpa using vt⟩
    · obtain rfl : i = 0 := by omega
      exact l1
    · rintro rfl
      have := hm _ (List.mem_singleton_self _); rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
  | succ j ih =>
    intro hj s hpc h21 h18 h13 h15 h16 hA hL
    obtain ⟨t, st, pt, rt, l1, l2, e, vt⟩ := key (j + 1) hj s hpc h21 h18 h13 h15 h16 hA hL
    obtain ⟨u, su, pu, ru, lu, mu, vu⟩ := ih (by omega) t pt (e j rfl) ((rt _ (by decide)).trans h18) ((rt _ (by decide)).trans h13)
      ((rt _ (by decide)).trans h15) ((rt _ (by decide)).trans h16) vt
      (fun i hi => by rw [l2 _ (adr_ne (by omega) (by omega) (by omega))]; exact hL i (by omega))
    refine ⟨u, (st.trans su).of_eq (by ring) (by ring), pu, rt.trans ru (fun _ h => h) (fun _ h => h), fun i hi => ?_, fun m hm => ?_, vu⟩
    · by_cases h : i = j + 1
      · subst h
        rw [mu, l1]
        intro r hr; rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; right; simp only; omega
      · exact lu i (by omega)
    · have h0 := hm _ (List.mem_singleton_self _)
      rw [mu, l2]
      · rintro rfl
        rw [bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega
      · intro r hr; rw [List.mem_singleton.1 hr]; simp only at h0 ⊢; omega

private def cfD1 : List (BitVec 32) := divInitC
private def cfD2 : List (BitVec 32) := divStoreC
shrincs_block cfSymD1 := symRun {} cfD1 0x1000#64 30
shrincs_block cfSymD2 := symRun {} cfD2 0x1000#64 30
private theorem cfIndD1 : allPcIndep cfD1 = true := rfl
private theorem cfIndD2 : allPcIndep cfD2 = true := rfl

/-- Registers changed by the digit loop. -/
def digClob : List Reg := .x19 :: .x13 :: .x15 :: .x16 :: limbClob

/-- One digit. -/
theorem cf_dig {image : Image} {b p : Word} (hm : CodeAt image b mulmodC) (hc : DivAt image b p)
    (n X A N k : Nat) (hn0 : 1 ≤ n) (hn : n ≤ 20) (hA8 : A % 8 = 0) (hA1 : 0x40a0 ≤ A) (hA2 : A + 296 ≤ 0x200000) (hN : N ≤ 9) (hk : k < N)
    (s : MachineState) (hpc : s.pc = p) (h9 : s.getReg .x9 = BitVec.ofNat 64 (0x4000 + 8 * (n - 1))) (h18 : s.getReg .x18 = 0x4000#64)
    (h19 : s.getReg .x19 = BitVec.ofNat 64 (A + 32 * k)) (h20 : s.getReg .x20 = BitVec.ofNat 64 (A + 32 * N)) (hX : X < 2 ^ (64 * n)) (hL : Lims s n X) :
    ∃ t, Steps image s (100 * n + 13) (142 * n + 13) t ∧ t.pc = p + BitVec.ofNat 64 (4 * if k + 1 = N then 21 else 0) ∧ RegsPreserved digClob s t ∧
      t.getReg .x19 = BitVec.ofNat 64 (A + 32 * (k + 1)) ∧ Lims t n (X / P_F) ∧ NodeAt t (BitVec.ofNat 64 (A + 32 * k)) (BitVec.ofNat 129 (X % P_F)) ∧
      MemEqOutside [(0x4000, 0x40a0), (A + 32 * k, A + 32 * (k + 1))] s t := by
  have hP : 0 < P_F := by norm_num [P_F]
  have s1 := symRun_reloc cfSymD1 cfIndD1 hc.init s hpc (by simp [Result.obligs, cfSymD1.res, Oblig.all])
  generalize hq1 : cfSymD1.res.pc.eval s + (p - 0x1000#64) = q1 at *
  have r1 : RegsPreserved digClob s (cfSymD1.res.st.toState s q1) := SymState.regsPreserved rfl s _
  have m1 := SymState.memEq_of_nil (st := cfSymD1.res.st) rfl s q1
  have v1 : (cfSymD1.res.st.toState s q1).getReg .x21 = s.getReg .x9 ∧ (cfSymD1.res.st.toState s q1).getReg .x13 = BitVec.ofNat 64 (2 ^ 32) ∧
      (cfSymD1.res.st.toState s q1).getReg .x15 = 0#64 ∧ (cfSymD1.res.st.toState s q1).getReg .x16 = 0#64 ∧
      NatRegs (cfSymD1.res.st.toState s q1) .x10 .x11 .x12 0 := by
    simp only [NatRegs, SymState.toState_getReg, cfSymD1.res, RegFile.get, E.eval, BinOp.eval, Nat.zero_div, and_self, true_and]
    try decide
  have p1 : (cfSymD1.res.st.toState s q1).pc = p + BitVec.ofNat 64 (4 * 8) := hq1.symm.trans (bv_reloc_eq p _ _ (by simp [cfSymD1.res, E.eval]))
  have k1 : (cfSymD1.res.st.toState s q1).getReg .x19 = s.getReg .x19 := rfl
  generalize cfSymD1.res.st.toState s q1 = t1 at *
  obtain ⟨t2, s2, p2, r2, l2, m2, v2⟩ := cf_limbs hm hc n X hn (n - 1) (by omega) t1 p1 (v1.1.trans h9) ((r1 _ (by decide)).trans h18) v1.2.1 v1.2.2.1 v1.2.2.2.1
    (by rw [Nat.sub_add_cancel hn0, Nat.div_eq_of_lt hX]; exact v1.2.2.2.2) (by rw [Nat.sub_add_cancel hn0]; intro j hj; rw [m1]; exact hL j hj)
  rw [Nat.sub_add_cancel hn0] at s2 l2 m2
  have e19 : t2.getReg .x19 = BitVec.ofNat 64 (A + 32 * k) := by rw [r2 _ (by decide), k1, h19]
  have e20 : t2.getReg .x20 = BitVec.ofNat 64 (A + 32 * N) := by rw [r2 _ (by decide), r1 _ (by decide), h20]
  have s3 := symRun_reloc cfSymD2 cfIndD2 hc.st t2 p2 (by
    simp only [Result.obligs, cfSymD2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e19]
    have hMB : 0x200000 ≤ MEMORY_BYTES := by decide
    refine ⟨?_, ?_, ?_⟩ <;> lane_acc)
  have eg : BitVec.ofNat 64 (A + 32 * k) + 32#64 = BitVec.ofNat 64 (A + 32 * (k + 1)) := bv_ofNat_add _ 32
  have hmem : ∀ q3 m, (∀ i < 3, m ≠ BitVec.ofNat 64 (A + 32 * k + 8 * i)) → (cfSymD2.res.st.toState t2 q3).getMem m = t2.getMem m := by
    intro q3 m hm
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv
    simp only [cfSymD2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, e19]
    · have := hm 2 (by omega); rwa [← bv_ofNat_add] at this
    · have := hm 1 (by omega); rwa [← bv_ofNat_add] at this
    · have := hm 0 (by omega); rwa [← bv_ofNat_add] at this
  refine ⟨_, ((s1.trans s2).trans s3).of_eq (by simp only [cfSymD1.res, cfSymD2.res]; omega) (by simp only [cfSymD1.res, cfSymD2.res]; omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, cfSymD2.res, E.eval, BinOp.eval, CmpOp.eval, e19, e20, eg, bv_ult_eq, decide_eq_true_eq]
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases h0 : k + 1 = N
    · rw [if_pos h0, if_neg (by omega)]
      exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h0, if_pos (by omega)]
      exact bv_reloc_off p _ _ _ (by decide)
  · exact (r1.trans r2 (fun _ h => h) (by decide)).trans (SymState.regsPreserved (clob := [.x19]) rfl t2 _) (fun _ h => h) (by decide)
  · simp only [SymState.toState_getReg, cfSymD2.res, RegFile.get, E.eval, BinOp.eval, e19, eg]
  · intro j hj
    rw [hmem _ _ fun i hi => adr_ne (by omega) (by omega) (by omega)]; exact l2 j hj
  · rw [nodeAt_nat (Nat.mod_lt _ hP), ← e19]
    have a0 := read_reg cfSymD2.res.st t2 (cfSymD2.res.pc.eval t2 + (p + BitVec.ofNat 64 (4 * 16) - 0x1000#64)) .x19 0#64 (v := .reg .x10) rfl
    rw [BitVec.add_zero] at a0
    exact ⟨a0.trans v2.1, (read_reg _ t2 _ .x19 _ (v := .reg .x11) rfl).trans v2.2.1, (read_reg _ t2 _ .x19 _ (v := .reg .x12) rfl).trans v2.2.2⟩
  · intro m hm
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    rw [hmem, m2, m1]
    · intro r hr; rw [List.mem_singleton.1 hr]; simp only; omega
    · rintro i hi rfl
      rw [bv_ofNat_toNat_of_lt (by omega)] at h2; omega

/-! ### All digits -/

theorem coefsOf_length : ∀ n X, (coefsOf n X).length = n
  | 0, _ => rfl
  | n + 1, X => by rw [coefsOf, List.length_cons, coefsOf_length n]

theorem coefsOf_getD : ∀ n X i, i < n → (coefsOf n X).getD i 0 = X / P_F ^ i % P_F
  | n + 1, X, 0, _ => by simp [coefsOf]
  | n + 1, X, i + 1, h => by
    rw [coefsOf, List.getD_cons_succ, coefsOf_getD n _ i (by omega), Nat.div_div_eq_div_mul, ← pow_succ']

/-- The digits `k, ..., N - 1`. -/
theorem cf_digs {image : Image} {b p : Word} (hm : CodeAt image b mulmodC) (hc : DivAt image b p)
    (n A N : Nat) (hn0 : 1 ≤ n) (hn : n ≤ 20) (hA8 : A % 8 = 0) (hA1 : 0x40a0 ≤ A) (hA2 : A + 296 ≤ 0x200000) (hN : N ≤ 9) :
    ∀ d k X, k + d + 1 = N → ∀ s : MachineState, s.pc = p → s.getReg .x9 = BitVec.ofNat 64 (0x4000 + 8 * (n - 1)) →
      s.getReg .x18 = 0x4000#64 → s.getReg .x19 = BitVec.ofNat 64 (A + 32 * k) → s.getReg .x20 = BitVec.ofNat 64 (A + 32 * N) → X < 2 ^ (64 * n) → Lims s n X →
      ∃ t, Steps image s ((100 * n + 13) * (d + 1)) ((142 * n + 13) * (d + 1)) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 21) ∧ RegsPreserved digClob s t ∧
        (∀ i < d + 1, NodeAt t (BitVec.ofNat 64 (A + 32 * (k + i))) (BitVec.ofNat 129 (X / P_F ^ i % P_F))) ∧
        MemEqOutside [(0x4000, 0x40a0), (A + 32 * k, A + 32 * N)] s t := by
  intro d
  induction d with
  | zero =>
    intro k X hk s hpc h9 h18 h19 h20 hX hL
    obtain ⟨t, st, pt, rt, -, -, nt, mt⟩ := cf_dig hm hc n X A N k hn0 hn hA8 hA1 hA2 hN (by omega) s hpc h9 h18 h19 h20 hX hL
    rw [if_pos (by omega)] at pt
    refine ⟨t, st.of_eq (by omega) (by omega), pt, rt, fun i hi => ?_, ?_⟩
    · obtain rfl : i = 0 := by omega
      simpa using nt
    · rw [show N = k + 1 by omega]; exact mt
  | succ d ih =>
    intro k X hk s hpc h9 h18 h19 h20 hX hL
    obtain ⟨t, st, pt, rt, et, lt, nt, mt⟩ := cf_dig hm hc n X A N k hn0 hn hA8 hA1 hA2 hN (by omega) s hpc h9 h18 h19 h20 hX hL
    rw [if_neg (by omega), show p + BitVec.ofNat 64 (4 * 0) = p from BitVec.add_zero p] at pt
    obtain ⟨u, su, pu, ru, nu, mu⟩ := ih (k + 1) (X / P_F) (by omega) t pt ((rt _ (by decide)).trans h9) ((rt _ (by decide)).trans h18) et
      ((rt _ (by decide)).trans h20) (lt_of_le_of_lt (Nat.div_le_self _ _) hX) lt
    refine ⟨u, (st.trans su).of_eq (by ring) (by ring), pu, rt.trans ru (fun _ h => h) (fun _ h => h), fun i hi => ?_, fun m hm => ?_⟩
    · cases i with
      | zero =>
        have hf : ∀ j < 3, u.getMem (BitVec.ofNat 64 (A + 32 * k + 8 * j)) = t.getMem (BitVec.ofNat 64 (A + 32 * k + 8 * j)) := fun j hj => mu _ fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rw [bv_ofNat_toNat_of_lt (by omega)]
          rcases hr with rfl | rfl <;> simp only <;> omega
        obtain ⟨n0, n1, n2⟩ := nt
        rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add] at n1
        rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add] at n2
        rw [pow_zero, Nat.div_one]
        refine ⟨(hf 0 (by omega)).trans n0, ?_, ?_⟩
        · rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact (hf 1 (by omega)).trans n1
        · rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; exact (hf 2 (by omega)).trans n2
      | succ i =>
        have h := nu i (by omega)
        rw [Nat.div_div_eq_div_mul, ← pow_succ', show k + 1 + i = k + (i + 1) by omega] at h
        exact h
    · have h1 := hm _ (List.mem_cons_self ..)
      have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only at h1 h2
      rw [mu, mt] <;> · intro r hr
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with rfl | rfl <;> simp only <;> omega

end ShrincsGolfCandidate.S2769.Machine.FieldRun
