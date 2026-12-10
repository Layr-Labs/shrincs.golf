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

/-! ### One limb -/

private def cfL1 : List (BitVec 32) := (coefsBodyC.drop 44).take 1
private def cfL2 : List (BitVec 32) := (coefsBodyC.drop 46).take 2
private def cfL3 : List (BitVec 32) := (coefsBodyC.drop 49).take 4

private theorem lwu_hi (w : Nat) (hw : w < 2 ^ 64) :
    LoadKind.wu.fromWord (BitVec.ofNat 64 w) 4 = BitVec.ofNat 64 (w / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [LoadKind.fromWord, extractWord32, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

private theorem lwu_lo (w : Nat) (hw : w < 2 ^ 64) :
    LoadKind.wu.fromWord (BitVec.ofNat 64 w) 0 = BitVec.ofNat 64 (w % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [LoadKind.fromWord, extractWord32, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega
shrincs_block cfSymL1 := symRun {} cfL1 0x1000#64 30
shrincs_block cfSymL2 := symRun {} cfL2 0x1000#64 30
shrincs_block cfSymL3 := symRun {} cfL3 0x1000#64 30
private theorem cfInd1 : allPcIndep cfL1 = true := rfl
private theorem cfInd2 : allPcIndep cfL2 = true := rfl
private theorem cfInd3 : allPcIndep cfL3 = true := rfl

/-- Registers changed by one limb. -/
def limbClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x17, .x21, .x23, .x28, .x29, .x30, .x31]

theorem or32 (A B : Nat) (a1 : A < 2 ^ 32) (a2 : B < 2 ^ 32) : BitVec.ofNat 64 A <<< 32 ||| BitVec.ofNat 64 B = BitVec.ofNat 64 (A * 2 ^ 32 + B) := by
  have h1 := nat_lor_eq_add_of_shift (b := A) a2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, bv_shl_ofNat_toNat A 32 (by decide) (by omega), wof, wof, Nat.mod_eq_of_lt (by omega : B < _), Nat.mod_eq_of_lt (by omega), Nat.add_comm, ← h1,
    Nat.shiftLeft_eq, Nat.or_comm]

theorem small_regs {s : MachineState} {a b c : Reg} {x : Nat} (hx : x < 2 ^ 32) (ha : s.getReg a = BitVec.ofNat 64 x) (hb : s.getReg b = 0#64)
    (hc : s.getReg c = 0#64) : NatRegs s a b c x := by
  refine ⟨ha, ?_, ?_⟩
  · rw [hb, Nat.div_eq_of_lt (by omega)]
  · rw [hc, Nat.div_eq_of_lt (by omega)]

theorem small_lt {c : Nat} (h : c < 2 ^ 32) : c < P_F := lt_trans h (by norm_num [P_F])

theorem cf_limb {image : Image} {b pB : Word} (hm : CodeAt image b mulmodC) (hc : CoefsCodeAt image b pB)
    (r w j : Nat) (hr : r < P_F) (hw : w < 2 ^ 64) (hj : j < 20) (s : MachineState) (hpc : s.pc = pB + BitVec.ofNat 64 (4 * 44))
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j)) (h18 : s.getReg .x18 = 0x4000#64) (h13 : s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32))
    (h15 : s.getReg .x15 = 0#64) (h16 : s.getReg .x16 = 0#64) (hA : NatRegs s .x10 .x11 .x12 r)
    (hn : s.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 w) :
    ∃ t, Steps image s 109 157 t ∧ t.pc = pB + BitVec.ofNat 64 (4 * if j = 0 then 53 else 44) ∧ RegsPreserved limbClob s t ∧
      t.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 ((r * 2 ^ 64 + w) / P_F) ∧
      (∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t.getMem m = s.getMem m) ∧ (∀ i, j = i + 1 → t.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * i)) ∧
      NatRegs t .x10 .x11 .x12 ((r * 2 ^ 64 + w) % P_F) := by
  have hAd : accessValid (BitVec.ofNat 64 (0x4000 + 8 * j)) 8 = true := accessValid_of_align8 (by omega) (by simp only [MEMORY_BYTES]; omega)
  have hAl : (BitVec.ofNat 64 (0x4000 + 8 * j)).toNat % 8 = 0 := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have hAd4hi : accessValid (BitVec.ofNat 64 (0x4000 + 8 * j) + 4#64) 4 = true := by
    have : BitVec.ofNat 64 (0x4000 + 8 * j) + 4#64 = BitVec.ofNat 64 (0x4000 + 8 * j + 4) := (BitVec.ofNat_add ..).symm
    rw [this]; exact accessValid_of_nat _ 4 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hAd4lo : accessValid (BitVec.ofNat 64 (0x4000 + 8 * j)) 4 = true :=
    accessValid_of_nat _ 4 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hhi : w / 2 ^ 32 < 2 ^ 32 := by omega
  have hlo : w % 2 ^ 32 < 2 ^ 32 := by omega
  have hP : 0 < P_F := by norm_num [P_F]
  -- high half
  have s1 := symRun_reloc cfSymL1 cfInd1 (CodeAt.sub hc.s0 44 1 (by decide)) s hpc (by
    simp only [Result.obligs, cfSymL1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h21]; exact ⟨hAl, hAd4hi⟩)
  generalize hq1 : cfSymL1.res.pc.eval s + (pB + BitVec.ofNat 64 (4 * 44) - 0x1000#64) = q1 at *
  have r1 : RegsPreserved [.x14] s (cfSymL1.res.st.toState s q1) := SymState.regsPreserved rfl s _
  have m1 := SymState.memEq_of_nil (st := cfSymL1.res.st) rfl s q1
  have v1 : (cfSymL1.res.st.toState s q1).getReg .x14 = BitVec.ofNat 64 (w / 2 ^ 32) := by
    simp only [SymState.toState_getReg, cfSymL1.res, RegFile.get, E.eval, BinOp.eval, h21, hn]
    exact lwu_hi w hw
  have p1 : (cfSymL1.res.st.toState s q1).pc = pB + BitVec.ofNat 64 (4 * 45) := hq1.symm.trans (bv_reloc_off pB _ _ _ (by simp [cfSymL1.res, E.eval]))
  generalize cfSymL1.res.st.toState s q1 = t1 at *
  obtain ⟨wc0, offc0, hwc0, hdc0, htc0⟩ := hc.c0
  have hf := (CodeAt.fetch_at hwc0 0 _ rfl t1 (p1.trans (BitVec.add_zero _).symm)).trans hdc0
  obtain ⟨t2, s2, p2, r2, m2, v2, u2⟩ := mmCall hm hf (p1 ▸ htc0)
    (by
      rw [p1, show pB + BitVec.ofNat 64 (4 * 45) + 4#64 = (pB + BitVec.ofNat 64 (4 * 46)) + BitVec.ofNat 64 (4 * 0) by
        simp only [BitVec.add_assoc]; exact congrArg (pB + ·) (by decide)]
      exact ret_align hc.s1.2.1 0) r (2 ^ 32) (w / 2 ^ 32) hr le_rfl (small_lt hhi) (fun _ => hhi)
    ⟨(r1 _ (by decide)).trans hA.1, (r1 _ (by decide)).trans hA.2.1, (r1 _ (by decide)).trans hA.2.2⟩ ((r1 _ (by decide)).trans h13)
    (small_regs hhi v1 ((r1 _ (by decide)).trans h15) ((r1 _ (by decide)).trans h16))
  have p2' : t2.pc = pB + BitVec.ofNat 64 (4 * 46) + BitVec.ofNat 64 (4 * 0) := by
    rw [p2, p1]; simp only [BitVec.add_assoc]; exact congrArg (pB + ·) (by decide)
  have t2_21 : t2.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j) := (r2 .x21 (by decide)).trans ((r1 .x21 (by decide)).trans h21)
  -- low half
  have s3 := symRun_reloc cfSymL2 cfInd2 (CodeAt.sub hc.s1 0 2 (by decide)) t2 p2' (by
    simp only [Result.obligs, cfSymL2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, t2_21, BitVec.add_zero]; exact ⟨hAl, hAd4lo⟩)
  generalize hq3 : cfSymL2.res.pc.eval t2 + (pB + BitVec.ofNat 64 (4 * 46) + BitVec.ofNat 64 (4 * 0) - 0x1000#64) = q3 at *
  have r3 : RegsPreserved [.x14, .x23] t2 (cfSymL2.res.st.toState t2 q3) := SymState.regsPreserved rfl t2 _
  have m3 := SymState.memEq_of_nil (st := cfSymL2.res.st) rfl t2 q3
  have v3 : (cfSymL2.res.st.toState t2 q3).getReg .x23 = BitVec.ofNat 64 ((r * 2 ^ 32 + w / 2 ^ 32) / P_F) <<< 32 ∧
      (cfSymL2.res.st.toState t2 q3).getReg .x14 = BitVec.ofNat 64 (w % 2 ^ 32) := by
    simp only [SymState.toState_getReg, cfSymL2.res, RegFile.get, E.eval, BinOp.eval, u2, t2_21, BitVec.add_zero, m2, m1, hn]
    exact ⟨rfl, lwu_lo w hw⟩
  have p3 : (cfSymL2.res.st.toState t2 q3).pc = pB + BitVec.ofNat 64 (4 * 48) :=
    hq3.symm.trans (by rw [BitVec.add_assoc]; exact bv_reloc_off pB (BitVec.ofNat 64 (4 * 46) + BitVec.ofNat 64 (4 * 0)) _ (BitVec.ofNat 64 (4 * 48)) (by simp [cfSymL2.res, E.eval]))
  generalize cfSymL2.res.st.toState t2 q3 = t3 at *
  obtain ⟨wc1, offc1, hwc1, hdc1, htc1⟩ := hc.c1
  have hf := (CodeAt.fetch_at hwc1 0 _ rfl t3 (p3.trans (BitVec.add_zero _).symm)).trans hdc1
  have r13 : RegsPreserved limbClob s t3 := (r1.trans r2 (c := limbClob) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)
  obtain ⟨t4, s4, p4, r4, m4, v4, u4⟩ := mmCall hm hf (p3 ▸ htc1)
    (by
      rw [p3, show pB + BitVec.ofNat 64 (4 * 48) + 4#64 = (pB + BitVec.ofNat 64 (4 * 49)) + BitVec.ofNat 64 (4 * 0) by
        simp only [BitVec.add_assoc]; exact congrArg (pB + ·) (by decide)]
      exact ret_align hc.s2.2.1 0) _ (2 ^ 32) (w % 2 ^ 32) (Nat.mod_lt _ hP) le_rfl (small_lt hlo) (fun _ => hlo)
    ⟨(r3 _ (by decide)).trans v2.1, (r3 _ (by decide)).trans v2.2.1, (r3 _ (by decide)).trans v2.2.2⟩ ((r13 _ (by decide)).trans h13)
    (small_regs hlo v3.2 ((r13 _ (by decide)).trans h15) ((r13 _ (by decide)).trans h16))
  have p4' : t4.pc = pB + BitVec.ofNat 64 (4 * 49) + BitVec.ofNat 64 (4 * 0) := by
    rw [p4, p3]; simp only [BitVec.add_assoc]; exact congrArg (pB + ·) (by decide)
  have r14 : RegsPreserved limbClob s t4 := r13.trans r4 (fun _ h => h) (by decide)
  have e21 : t4.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j) := by rw [r4 _ (by decide), r3 _ (by decide), r2 _ (by decide), r1 _ (by decide), h21]
  have e18 := (r14 .x18 (by decide)).trans h18
  have e23 := (r4 .x23 (by decide)).trans v3.1
  rw [← (half_math r w).1] at v4
  have hq : BitVec.ofNat 64 ((r * 2 ^ 32 + w / 2 ^ 32) / P_F) <<< 32 ||| BitVec.ofNat 64 (((r * 2 ^ 32 + w / 2 ^ 32) % P_F * 2 ^ 32 + w % 2 ^ 32) / P_F) =
      BitVec.ofNat 64 ((r * 2 ^ 64 + w) / P_F) := by
    rw [(half_math r w).2]; exact or32 _ _ (half_lt hr hhi) (half_lt (Nat.mod_lt _ hP) hlo)
  -- store and branch
  have s5 := symRun_reloc cfSymL3 cfInd3 (CodeAt.sub hc.s2 0 4 (by decide)) t4 p4' (by
    simp only [Result.obligs, cfSymL3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e21, BitVec.add_zero]; exact hAd)
  have eg : (BitVec.ofNat 64 (0x4000 + 8 * j) + 18446744073709551608#64).toNat = 0x4000 + 8 * j - 8 := by
    simp only [wadd, wof]; omega
  refine ⟨_, ((((s1.trans s2).trans s3).trans s4).trans s5).of_eq rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, cfSymL3.res, E.eval, BinOp.eval, CmpOp.eval, e21, e18, bv_uge_eq, eg, decide_eq_true_eq]
    rw [show (0x4000#64 : Word).toNat = 0x4000 from rfl]
    by_cases h0 : j = 0
    · rw [if_pos h0, if_neg (by omega), BitVec.add_assoc]
      exact bv_reloc_off pB _ _ _ (by decide)
    · rw [if_neg h0, if_pos (by omega), BitVec.add_assoc]
      exact bv_reloc_off pB _ _ _ (by decide)
  · exact r14.trans (SymState.regsPreserved (clob := [.x21, .x23]) rfl t4 _) (fun _ h => h) (by decide)
  · rw [← hq, ← e23, ← u4, ← e21, SymState.toState_getMem]
    simp only [cfSymL3.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, if_true]
  · intro m hm
    rw [SymState.toState_getMem, memEval_eq_of_ne, m4, m3, m2, m1]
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
theorem cf_limbs {image : Image} {b pB : Word} (hm : CodeAt image b mulmodC) (hc : CoefsCodeAt image b pB)
    (n X : Nat) (hn : n ≤ 20) : ∀ j < n, ∀ s : MachineState, s.pc = pB + BitVec.ofNat 64 (4 * 44) →
      s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j) → s.getReg .x18 = 0x4000#64 → s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32) →
      s.getReg .x15 = 0#64 → s.getReg .x16 = 0#64 → NatRegs s .x10 .x11 .x12 (X / 2 ^ (64 * (j + 1)) % P_F) → Lims s (j + 1) X →
      ∃ t, Steps image s (109 * (j + 1)) (157 * (j + 1)) t ∧ t.pc = pB + BitVec.ofNat 64 (4 * 53) ∧ RegsPreserved limbClob s t ∧
        Lims t (j + 1) (X / P_F) ∧ MemEqOutside [(0x4000, 0x4000 + 8 * (j + 1))] s t ∧ NatRegs t .x10 .x11 .x12 (X % P_F) := by
  have hP : 0 < P_F := by norm_num [P_F]
  -- one turn, with its meaning for `X`
  have key : ∀ j < n, ∀ s : MachineState, s.pc = pB + BitVec.ofNat 64 (4 * 44) →
      s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j) → s.getReg .x18 = 0x4000#64 → s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32) →
      s.getReg .x15 = 0#64 → s.getReg .x16 = 0#64 → NatRegs s .x10 .x11 .x12 (X / 2 ^ (64 * (j + 1)) % P_F) → Lims s (j + 1) X →
      ∃ t, Steps image s 109 157 t ∧ t.pc = pB + BitVec.ofNat 64 (4 * if j = 0 then 53 else 44) ∧ RegsPreserved limbClob s t ∧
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

private def cfD1 : List (BitVec 32) := (coefsBodyC.drop 36).take 8
private def cfD2 : List (BitVec 32) := (coefsBodyC.drop 53).take 5
shrincs_block cfSymD1 := symRun {} cfD1 0x1000#64 30
shrincs_block cfSymD2 := symRun {} cfD2 0x1000#64 30
private theorem cfIndD1 : allPcIndep cfD1 = true := rfl
private theorem cfIndD2 : allPcIndep cfD2 = true := rfl

/-- Registers changed by the digit loop. -/
def digClob : List Reg := .x19 :: .x13 :: .x15 :: .x16 :: limbClob

/-- One digit. -/
theorem cf_dig {image : Image} {b pB : Word} (hm : CodeAt image b mulmodC) (hc : CoefsCodeAt image b pB)
    (n X A N k : Nat) (hn0 : 1 ≤ n) (hn : n ≤ 20) (hA8 : A % 8 = 0) (hA1 : 0x40a0 ≤ A) (hA2 : A + 296 ≤ 0x200000) (hN : N ≤ 9) (hk : k < N)
    (s : MachineState) (hpc : s.pc = pB + BitVec.ofNat 64 (4 * 36)) (h9 : s.getReg .x9 = BitVec.ofNat 64 (0x4000 + 8 * (n - 1))) (h18 : s.getReg .x18 = 0x4000#64)
    (h19 : s.getReg .x19 = BitVec.ofNat 64 (A + 32 * k)) (h20 : s.getReg .x20 = BitVec.ofNat 64 (A + 32 * N)) (hX : X < 2 ^ (64 * n)) (hL : Lims s n X) :
    ∃ t, Steps image s (109 * n + 13) (157 * n + 13) t ∧ t.pc = pB + BitVec.ofNat 64 (4 * if k + 1 = N then 58 else 36) ∧ RegsPreserved digClob s t ∧
      t.getReg .x19 = BitVec.ofNat 64 (A + 32 * (k + 1)) ∧ Lims t n (X / P_F) ∧ NodeAt t (BitVec.ofNat 64 (A + 32 * k)) (BitVec.ofNat 129 (X % P_F)) ∧
      MemEqOutside [(0x4000, 0x40a0), (A + 32 * k, A + 32 * (k + 1))] s t := by
  have hP : 0 < P_F := by norm_num [P_F]
  have s1 := symRun_reloc cfSymD1 cfIndD1 (CodeAt.sub hc.s0 36 8 (by decide)) s hpc (by simp [Result.obligs, cfSymD1.res, Oblig.all])
  generalize hq1 : cfSymD1.res.pc.eval s + (pB + BitVec.ofNat 64 (4 * 36) - 0x1000#64) = q1 at *
  have r1 : RegsPreserved digClob s (cfSymD1.res.st.toState s q1) := SymState.regsPreserved rfl s _
  have m1 := SymState.memEq_of_nil (st := cfSymD1.res.st) rfl s q1
  have v1 : (cfSymD1.res.st.toState s q1).getReg .x21 = s.getReg .x9 ∧ (cfSymD1.res.st.toState s q1).getReg .x13 = BitVec.ofNat 64 (2 ^ 32) ∧
      (cfSymD1.res.st.toState s q1).getReg .x15 = 0#64 ∧ (cfSymD1.res.st.toState s q1).getReg .x16 = 0#64 ∧
      NatRegs (cfSymD1.res.st.toState s q1) .x10 .x11 .x12 0 := by
    simp only [NatRegs, SymState.toState_getReg, cfSymD1.res, RegFile.get, E.eval, BinOp.eval, Nat.zero_div, and_self, true_and]
    try decide
  have p1 : (cfSymD1.res.st.toState s q1).pc = pB + BitVec.ofNat 64 (4 * 44) := hq1.symm.trans (bv_reloc_off pB _ _ _ (by simp [cfSymD1.res, E.eval]))
  have k1 : (cfSymD1.res.st.toState s q1).getReg .x19 = s.getReg .x19 := rfl
  generalize cfSymD1.res.st.toState s q1 = t1 at *
  obtain ⟨t2, s2, p2, r2, l2, m2, v2⟩ := cf_limbs hm hc n X hn (n - 1) (by omega) t1 p1 (v1.1.trans h9) ((r1 _ (by decide)).trans h18) v1.2.1 v1.2.2.1 v1.2.2.2.1
    (by rw [Nat.sub_add_cancel hn0, Nat.div_eq_of_lt hX]; exact v1.2.2.2.2) (by rw [Nat.sub_add_cancel hn0]; intro j hj; rw [m1]; exact hL j hj)
  rw [Nat.sub_add_cancel hn0] at s2 l2 m2
  have e19 : t2.getReg .x19 = BitVec.ofNat 64 (A + 32 * k) := by rw [r2 _ (by decide), k1, h19]
  have e20 : t2.getReg .x20 = BitVec.ofNat 64 (A + 32 * N) := by rw [r2 _ (by decide), r1 _ (by decide), h20]
  have p2' : t2.pc = pB + BitVec.ofNat 64 (4 * 49) + BitVec.ofNat 64 (4 * 4) := by
    rw [p2]; simp only [BitVec.add_assoc]; exact congrArg (pB + ·) (by decide)
  have s3 := symRun_reloc cfSymD2 cfIndD2 (CodeAt.sub hc.s2 4 5 (by decide)) t2 p2' (by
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
    · rw [if_pos h0, if_neg (by omega), BitVec.add_assoc]
      exact bv_reloc_off pB (BitVec.ofNat 64 (4 * 49) + BitVec.ofNat 64 (4 * 4)) _ (BitVec.ofNat 64 (4 * 58)) (by decide)
    · rw [if_neg h0, if_pos (by omega), BitVec.add_assoc]
      exact bv_reloc_off pB (BitVec.ofNat 64 (4 * 49) + BitVec.ofNat 64 (4 * 4)) _ (BitVec.ofNat 64 (4 * 36)) (by decide)
  · exact (r1.trans r2 (fun _ h => h) (by decide)).trans (SymState.regsPreserved (clob := [.x19]) rfl t2 _) (fun _ h => h) (by decide)
  · simp only [SymState.toState_getReg, cfSymD2.res, RegFile.get, E.eval, BinOp.eval, e19, eg]
  · intro j hj
    rw [hmem _ _ fun i hi => adr_ne (by omega) (by omega) (by omega)]; exact l2 j hj
  · rw [nodeAt_nat (Nat.mod_lt _ hP), ← e19]
    have a0 := read_reg cfSymD2.res.st t2 (cfSymD2.res.pc.eval t2 + (pB + BitVec.ofNat 64 (4 * 49) + BitVec.ofNat 64 (4 * 4) - 0x1000#64)) .x19 0#64 (v := .reg .x10) rfl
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
theorem cf_digs {image : Image} {b pB : Word} (hm : CodeAt image b mulmodC) (hc : CoefsCodeAt image b pB)
    (n A N : Nat) (hn0 : 1 ≤ n) (hn : n ≤ 20) (hA8 : A % 8 = 0) (hA1 : 0x40a0 ≤ A) (hA2 : A + 296 ≤ 0x200000) (hN : N ≤ 9) :
    ∀ d k X, k + d + 1 = N → ∀ s : MachineState, s.pc = pB + BitVec.ofNat 64 (4 * 36) → s.getReg .x9 = BitVec.ofNat 64 (0x4000 + 8 * (n - 1)) →
      s.getReg .x18 = 0x4000#64 → s.getReg .x19 = BitVec.ofNat 64 (A + 32 * k) → s.getReg .x20 = BitVec.ofNat 64 (A + 32 * N) → X < 2 ^ (64 * n) → Lims s n X →
      ∃ t, Steps image s ((109 * n + 13) * (d + 1)) ((157 * n + 13) * (d + 1)) t ∧ t.pc = pB + BitVec.ofNat 64 (4 * 58) ∧ RegsPreserved digClob s t ∧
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
    rw [if_neg (by omega)] at pt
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
