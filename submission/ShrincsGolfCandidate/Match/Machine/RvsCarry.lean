import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.Match.Machine.SignVmSafe
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.SignVmSafe
def carryCode : List (BitVec 32) := [
  0x02861293#32, --  0: slli t0, a2, 40
  0x0185d313#32, --  1: srli t1, a1, 24
  0x006282b3#32, --  2: add  t0, t0, t1
  0x02d2d333#32, --  3: divu t1, t0, a3
  0x02d2f2b3#32, --  4: remu t0, t0, a3
  0x02c29293#32, --  5: slli t0, t0, 44
  0x02859393#32, --  6: slli t2, a1, 40
  0x0143d393#32, --  7: srli t2, t2, 20
  0x007282b3#32, --  8: add  t0, t0, t2
  0x02c55393#32, --  9: srli t2, a0, 44
  0x007282b3#32, -- 10: add  t0, t0, t2
  0x02d2d3b3#32, -- 11: divu t2, t0, a3
  0x02d2f2b3#32, -- 12: remu t0, t0, a3
  0x02c29293#32, -- 13: slli t0, t0, 44
  0x01451513#32, -- 14: slli a0, a0, 20
  0x01455513#32, -- 15: srli a0, a0, 20
  0x00a282b3#32, -- 16: add  t0, t0, a0
  0x02d2d533#32, -- 17: divu a0, t0, a3
  0x02d2f633#32, -- 18: remu a2, t0, a3
  0x02c39593#32, -- 19: slli a1, t2, 44
  0x00b50533#32, -- 20: add  a0, a0, a1
  0x01831593#32, -- 21: slli a1, t1, 24
  0x0143d393#32, -- 22: srli t2, t2, 20
  0x007585b3#32, -- 23: add  a1, a1, t2
  0x00008067#32  -- 24: jalr x0, x1, 0 (ret)
]
theorem carry_fits : carryCode.length ≤ 256 := by decide
namespace RvsCarry
private def blk0 : List (BitVec 32) := carryCode.take 5
private def blk1 : List (BitVec 32) := (carryCode.drop 5).take 8
private def blk2 : List (BitVec 32) := (carryCode.drop 13).take 6
private def blk3 : List (BitVec 32) := (carryCode.drop 19).take 5
shrincs_block sym0 := symRun {} blk0 0x1000#64 8
shrincs_block sym1 := symRun {} blk1 0x1000#64 12
shrincs_block sym2 := symRun {} blk2 0x1000#64 10
shrincs_block sym3 := symRun {} blk3 0x1000#64 8
private theorem indep0 : allPcIndep blk0 = true := rfl
private theorem indep1 : allPcIndep blk1 = true := rfl
private theorem indep2 : allPcIndep blk2 = true := rfl
private theorem indep3 : allPcIndep blk3 = true := rfl
private theorem pres0 : regFilePreserved [.x5, .x6] sym0.res.st.regs = true := rfl
private theorem pres1 : regFilePreserved [.x5, .x7] sym1.res.st.regs = true := rfl
private theorem pres2 : regFilePreserved [.x5, .x10, .x12] sym2.res.st.regs = true := rfl
private theorem pres3 : regFilePreserved [.x7, .x10, .x11] sym3.res.st.regs = true := rfl
private theorem mem0 : sym0.res.st.mem = [] := rfl
private theorem mem1 : sym1.res.st.mem = [] := rfl
private theorem mem2 : sym2.res.st.mem = [] := rfl
private theorem mem3 : sym3.res.st.mem = [] := rfl
private theorem sh20 : (20#64 : Word).toNat % 64 = 20 := rfl
private theorem sh24 : (24#64 : Word).toNat % 64 = 24 := rfl
private theorem sh40 : (40#64 : Word).toNat % 64 = 40 := rfl
private theorem sh44 : (44#64 : Word).toNat % 64 = 44 := rfl
private theorem bv_shl_toNat (x : Word) (k : Nat) (hk : k < 64) :
    (x <<< k).toNat = (x.toNat % 2 ^ (64 - k)) * 2 ^ k := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have h64 : (2 : Nat) ^ 64 = 2 ^ (64 - k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
  rw [h64, Nat.mul_mod_mul_right]
private theorem bv_shr_toNat (x : Word) (k : Nat) :
    (x >>> k).toNat = x.toNat / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
private theorem bv_shl_shr_toNat' (x : Word) (a b : Nat) (ha : a < 64) (hb : b ≤ a) :
    ((x <<< a) >>> b).toNat = (x.toNat % 2 ^ (64 - a)) * 2 ^ (a - b) := by
  rw [bv_shr_toNat, bv_shl_toNat x a ha]
  have hab : (2 : Nat) ^ a = 2 ^ (a - b) * 2 ^ b := by rw [← pow_add]; congr 1; omega
  rw [hab, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by positivity)]
private theorem node_toNat_parts (nd : Node) :
    nd.toNat = (nodeLo0 nd).toNat + (nodeLo1 nd).toNat * 2 ^ 64 + nodeHiBit nd * 2 ^ 128 ∧
    nodeHiBit nd < 2 := by
  have hlt : nd.toNat < 2 ^ 129 := nd.isLt
  have h0 : (nodeLo0 nd).toNat = nd.toNat % 2 ^ 64 := by
    rw [nodeLo0, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have h1 : (nodeLo1 nd).toNat = (nd.toNat / 2 ^ 64) % 2 ^ 64 := by
    rw [nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hq : nd.toNat / 2 ^ 128 < 2 := Nat.div_lt_of_lt_mul (by exact hlt)
  have h2 : nodeHiBit nd = nd.toNat / 2 ^ 128 := by
    unfold nodeHiBit
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.mod_eq_of_lt hq]
    by_cases hb : nd.toNat / 2 ^ 128 = 1
    · rw [hb]; decide
    · have hz : nd.toNat / 2 ^ 128 = 0 := by omega
      rw [hz]; decide
  have hd0 := Nat.div_add_mod nd.toNat (2 ^ 64)
  have hd1 := Nat.div_add_mod (nd.toNat / 2 ^ 64) (2 ^ 64)
  have hd2 : (nd.toNat / 2 ^ 64) / 2 ^ 64 = nd.toNat / 2 ^ 128 := by
    rw [Nat.div_div_eq_div_mul]; rfl
  rw [hd2] at hd1
  refine ⟨?_, by omega⟩
  rw [h0, h1, h2]
  have h128 : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
  linarith
private theorem htCarryT_bounds (l : Nat) (hl : l < 4) :
    2 ≤ htCarryT l ∧ htCarryT l ≤ 2 ^ 20 := by
  interval_cases l <;> decide
private theorem divmod_base44 (nd : Node) (D : Nat) (hDlo : 2 ≤ D) (hDhi : D ≤ 2 ^ 20) :
    let lo := (nodeLo0 nd).toNat
    let hi := (nodeLo1 nd).toNat
    let b  := nodeHiBit nd
    let c2 := b * 2 ^ 40 + hi / 2 ^ 24
    let q2 := c2 / D
    let r2 := c2 % D
    let v1 := r2 * 2 ^ 44 + (hi % 2 ^ 24) * 2 ^ 20 + lo / 2 ^ 44
    let q1 := v1 / D
    let r1 := v1 % D
    let v0 := r1 * 2 ^ 44 + lo % 2 ^ 44
    let q0 := v0 / D
    let r0 := v0 % D
    c2 < 2 ^ 64 ∧ v1 < 2 ^ 64 ∧ v0 < 2 ^ 64 ∧
    q0 < 2 ^ 44 ∧ q1 < 2 ^ 44 ∧ q2 < 2 ^ 40 ∧
    nd.toNat / D = q2 * 2 ^ 88 + q1 * 2 ^ 44 + q0 ∧
    nd.toNat % D = r0 := by
  intro lo hi b c2 q2 r2 v1 q1 r1 v0 q0 r0
  obtain ⟨hnd, hb⟩ := node_toNat_parts nd
  have hlo : lo < 2 ^ 64 := (nodeLo0 nd).isLt
  have hhi : hi < 2 ^ 64 := (nodeLo1 nd).isLt
  have hDpos : 0 < D := by omega
  have hr2 : r2 < D := Nat.mod_lt _ hDpos
  have hr1 : r1 < D := Nat.mod_lt _ hDpos
  have hr0 : r0 < D := Nat.mod_lt _ hDpos
  have hhi_div : hi / 2 ^ 24 < 2 ^ 40 :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_le hhi (by decide))
  have hhi_mod : hi % 2 ^ 24 < 2 ^ 24 := Nat.mod_lt _ (by decide)
  have hlo_div : lo / 2 ^ 44 < 2 ^ 20 :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_le hlo (by decide))
  have hlo_mod : lo % 2 ^ 44 < 2 ^ 44 := Nat.mod_lt _ (by decide)
  have hc2_lt : c2 < 2 ^ 41 := by
    have : b ≤ 1 := by omega
    have h41 : (2 : Nat) ^ 40 + 2 ^ 40 = 2 ^ 41 := by decide
    have hmul : b * 2 ^ 40 ≤ 1 * 2 ^ 40 := Nat.mul_le_mul_right _ this
    dsimp only [c2]; linarith
  have hc2_64 : c2 < 2 ^ 64 := lt_trans hc2_lt (by decide)
  have hc1_lt : (hi % 2 ^ 24) * 2 ^ 20 + lo / 2 ^ 44 < 2 ^ 44 := by
    have h1 : hi % 2 ^ 24 + 1 ≤ 2 ^ 24 := hhi_mod
    have h2 : (hi % 2 ^ 24 + 1) * 2 ^ 20 ≤ 2 ^ 24 * 2 ^ 20 := Nat.mul_le_mul_right _ h1
    have h3 : (2 : Nat) ^ 24 * 2 ^ 20 = 2 ^ 44 := by decide
    linarith
  have hv1_ltD : v1 < D * 2 ^ 44 := by
    have h1 : r2 + 1 ≤ D := hr2
    have h2 : (r2 + 1) * 2 ^ 44 ≤ D * 2 ^ 44 := Nat.mul_le_mul_right _ h1
    dsimp only [v1]; linarith
  have hv0_ltD : v0 < D * 2 ^ 44 := by
    have h1 : r1 + 1 ≤ D := hr1
    have h2 : (r1 + 1) * 2 ^ 44 ≤ D * 2 ^ 44 := Nat.mul_le_mul_right _ h1
    dsimp only [v0]; linarith
  have hDmul : D * 2 ^ 44 ≤ 2 ^ 64 :=
    le_trans (Nat.mul_le_mul_right _ hDhi) (by decide)
  have hv1_lt64 : v1 < 2 ^ 64 := lt_of_lt_of_le hv1_ltD hDmul
  have hv0_lt64 : v0 < 2 ^ 64 := lt_of_lt_of_le hv0_ltD hDmul
  have hq0_lt : q0 < 2 ^ 44 := Nat.div_lt_of_lt_mul hv0_ltD
  have hq1_lt : q1 < 2 ^ 44 := Nat.div_lt_of_lt_mul hv1_ltD
  have hq2_lt : q2 < 2 ^ 40 := by
    apply Nat.div_lt_of_lt_mul
    have h1 : 2 * 2 ^ 40 ≤ D * 2 ^ 40 := Nat.mul_le_mul_right _ hDlo
    have h2 : (2 : Nat) * 2 ^ 40 = 2 ^ 41 := by decide
    linarith
  have hdm2 : D * q2 + r2 = c2 := Nat.div_add_mod c2 D
  have hdm1 : D * q1 + r1 = v1 := Nat.div_add_mod v1 D
  have hdm0 : D * q0 + r0 = v0 := Nat.div_add_mod v0 D
  have hlo_dm := Nat.div_add_mod lo (2 ^ 44)
  have hhi_dm := Nat.div_add_mod hi (2 ^ 24)
  have hsplit : nd.toNat =
      c2 * 2 ^ 88 + ((hi % 2 ^ 24) * 2 ^ 20 + lo / 2 ^ 44) * 2 ^ 44 + lo % 2 ^ 44 := by
    rw [hnd]; dsimp only [c2, lo, hi, b]
    have h1 : (2 : Nat) ^ 40 * 2 ^ 88 = 2 ^ 128 := by decide
    have h2 : (2 : Nat) ^ 24 * 2 ^ 64 = 2 ^ 88 := by decide
    have h3 : (2 : Nat) ^ 20 * 2 ^ 44 = 2 ^ 64 := by decide
    linarith
  have hv1_def : r2 * 2 ^ 44 + (hi % 2 ^ 24) * 2 ^ 20 + lo / 2 ^ 44 = v1 := rfl
  have hv0_def : r1 * 2 ^ 44 + lo % 2 ^ 44 = v0 := rfl
  have heq : nd.toNat = D * (q2 * 2 ^ 88 + q1 * 2 ^ 44 + q0) + r0 := by
    calc nd.toNat
        = c2 * 2 ^ 88 + ((hi % 2 ^ 24) * 2 ^ 20 + lo / 2 ^ 44) * 2 ^ 44 + lo % 2 ^ 44 := hsplit
      _ = (D * q2 + r2) * 2 ^ 88 + ((hi % 2 ^ 24) * 2 ^ 20 + lo / 2 ^ 44) * 2 ^ 44 + lo % 2 ^ 44 := by rw [hdm2]
      _ = D * (q2 * 2 ^ 88) + (r2 * 2 ^ 44 + (hi % 2 ^ 24) * 2 ^ 20 + lo / 2 ^ 44) * 2 ^ 44 + lo % 2 ^ 44 := by ring
      _ = D * (q2 * 2 ^ 88) + (D * q1 + r1) * 2 ^ 44 + lo % 2 ^ 44 := by rw [hv1_def, ← hdm1]
      _ = D * (q2 * 2 ^ 88 + q1 * 2 ^ 44) + (r1 * 2 ^ 44 + lo % 2 ^ 44) := by ring
      _ = D * (q2 * 2 ^ 88 + q1 * 2 ^ 44) + (D * q0 + r0) := by rw [hv0_def, ← hdm0]
      _ = D * (q2 * 2 ^ 88 + q1 * 2 ^ 44 + q0) + r0 := by ring
  refine ⟨hc2_64, hv1_lt64, hv0_lt64, hq0_lt, hq1_lt, hq2_lt, ?_, ?_⟩
  · rw [heq, Nat.mul_add_div hDpos, Nat.div_eq_of_lt hr0, Nat.add_zero]
  · rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr0]
private theorem pack_lo_nat (q0 q1 q2 : Nat) :
    (q0 + (q1 % 2 ^ 20) * 2 ^ 44) % 2 ^ 64 = (q2 * 2 ^ 88 + q1 * 2 ^ 44 + q0) % 2 ^ 64 := by
  have hdm := Nat.div_add_mod q1 (2 ^ 20)
  have h1 : q2 * 2 ^ 88 + q1 * 2 ^ 44 + q0 =
      (q2 * 2 ^ 24 + q1 / 2 ^ 20) * 2 ^ 64 + (q0 + (q1 % 2 ^ 20) * 2 ^ 44) := by
    have h20 : (2 : Nat) ^ 20 * 2 ^ 44 = 2 ^ 64 := by decide
    have h24 : (2 : Nat) ^ 24 * 2 ^ 64 = 2 ^ 88 := by decide
    linarith
  rw [h1, Nat.add_comm ((q2 * 2 ^ 24 + q1 / 2 ^ 20) * 2 ^ 64), Nat.add_mul_mod_self_right]
private theorem pack_hi_nat (q0 q1 q2 : Nat) (hq0 : q0 < 2 ^ 44) :
    (q2 * 2 ^ 24 + q1 / 2 ^ 20) % 2 ^ 64 = ((q2 * 2 ^ 88 + q1 * 2 ^ 44 + q0) / 2 ^ 64) % 2 ^ 64 := by
  have hdm := Nat.div_add_mod q1 (2 ^ 20)
  have h1 : q2 * 2 ^ 88 + q1 * 2 ^ 44 + q0 =
      (q2 * 2 ^ 24 + q1 / 2 ^ 20) * 2 ^ 64 + (q0 + (q1 % 2 ^ 20) * 2 ^ 44) := by
    have h20 : (2 : Nat) ^ 20 * 2 ^ 44 = 2 ^ 64 := by decide
    have h24 : (2 : Nat) ^ 24 * 2 ^ 64 = 2 ^ 88 := by decide
    linarith
  have hrem : q0 + (q1 % 2 ^ 20) * 2 ^ 44 < 2 ^ 64 := by
    have hm : q1 % 2 ^ 20 + 1 ≤ 2 ^ 20 := Nat.mod_lt _ (by decide)
    have hmul : (q1 % 2 ^ 20 + 1) * 2 ^ 44 ≤ 2 ^ 20 * 2 ^ 44 := Nat.mul_le_mul_right _ hm
    have h20 : (2 : Nat) ^ 20 * 2 ^ 44 = 2 ^ 64 := by decide
    linarith
  rw [h1, Nat.add_comm ((q2 * 2 ^ 24 + q1 / 2 ^ 20) * 2 ^ 64),
    Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hrem, Nat.zero_add]
end RvsCarry
theorem carry_run_safe {im : Image} {pc : Word} (h : CodeAt im pc carryCode)
    (s : MachineState) (nd : Node) (l : Nat) (hl : l < 4) (hp : s.pc = pc)
    (lo : s.getReg .x10 = nodeLo0 nd) (hi : s.getReg .x11 = nodeLo1 nd)
    (bit : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd)) (d : s.getReg .x13 = BitVec.ofNat 64 (htCarryT l)) :
    ∃ t k c, k ≤ 512 ∧ c ≤ 512 ∧ SafeSteps im s k c t ∧ Ret s t callerClob [] ∧
      t.getReg .x10 = BitVec.ofNat 64 (auth0Strip l nd).1 ∧ t.getReg .x11 = BitVec.ofNat 64 ((auth0Strip l nd).1 / 2^64) ∧ t.getReg .x12 = BitVec.ofNat 64 (auth0Strip l nd).2 := by
  open RvsCarry in
  have ⟨hDlo, hDhi⟩ := htCarryT_bounds l hl
  set D := htCarryT l with hD_def
  have hDpos : 0 < D := by omega
  have hD64 : D < 2 ^ 64 := lt_of_le_of_lt hDhi (by decide)
  have hDne : BitVec.ofNat 64 D ≠ 0#64 := by
    intro h0; have := congrArg BitVec.toNat h0; rw [bv_ofNat_toNat_of_lt hD64] at this; simp at this; omega
  obtain ⟨_, hb⟩ := node_toNat_parts nd
  have hb24 : nodeHiBit nd < 2 ^ 24 := lt_trans hb (by decide)
  have hb64 : nodeHiBit nd < 2 ^ 64 := lt_trans hb (by decide)
  set c2 := nodeHiBit nd * 2 ^ 40 + (nodeLo1 nd).toNat / 2 ^ 24
  set q2 := c2 / D
  set r2 := c2 % D
  set v1 := r2 * 2 ^ 44 + ((nodeLo1 nd).toNat % 2 ^ 24) * 2 ^ 20 + (nodeLo0 nd).toNat / 2 ^ 44
  set q1 := v1 / D
  set r1 := v1 % D
  set v0 := r1 * 2 ^ 44 + (nodeLo0 nd).toNat % 2 ^ 44
  set q0 := v0 / D
  set r0 := v0 % D
  obtain ⟨hc2_64, hv1_64, hv0_64, hq0_lt, hq1_lt, hq2_lt, hQ_eq, hR_eq⟩ :=
    divmod_base44 nd D hDlo hDhi
  have hr2_lt : r2 < 2 ^ 20 := lt_of_lt_of_le (Nat.mod_lt _ hDpos) hDhi
  have hr1_lt : r1 < 2 ^ 20 := lt_of_lt_of_le (Nat.mod_lt _ hDpos) hDhi
  have hr0_lt : r0 < 2 ^ 20 := lt_of_lt_of_le (Nat.mod_lt _ hDpos) hDhi
  have hr2_64 : r2 < 2 ^ 64 := lt_trans hr2_lt (by decide)
  have hr1_64 : r1 < 2 ^ 64 := lt_trans hr1_lt (by decide)
  have hr0_64 : r0 < 2 ^ 64 := lt_trans hr0_lt (by decide)
  have hq0_64 : q0 < 2 ^ 64 := lt_trans hq0_lt (by decide)
  have hq1_64 : q1 < 2 ^ 64 := lt_trans hq1_lt (by decide)
  have hq2_64 : q2 < 2 ^ 64 := lt_trans hq2_lt (by decide)
  have hsub0 : CodeAt im pc blk0 := by
    simpa [blk0] using CodeAt.sub h 0 5 (by decide)
  have hst0 := symRun_safe_reloc sym0 indep0 hsub0 s hp (by simp [obligsSafe, sym0.res, obligAllSafe])
  set u1 := sym0.res.st.toState s (sym0.res.pc.eval s + (pc - 0x1000#64)) with hu1_def
  have hu1_pc : u1.pc = pc + 20#64 := by
    simp only [hu1_def, SymState.toState_pc, sym0.res, E.eval]
    exact bv_reloc_eq pc _ _ rfl
  have hreg0 : RegsPreserved [.x5, .x6] s u1 := SymState.regsPreserved pres0 s _
  have hmem0 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil mem0 s _
  have hc2_bv : (BitVec.ofNat 64 (nodeHiBit nd) <<< 40) + (nodeLo1 nd >>> 24) = BitVec.ofNat 64 c2 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_shl_toNat _ 40 (by decide), bv_shr_toNat _ 24,
      bv_ofNat_toNat_of_lt hb64, Nat.mod_eq_of_lt hb24,
      bv_ofNat_toNat_of_lt hc2_64, Nat.mod_eq_of_lt hc2_64]
  have hu1_x5 : u1.getReg .x5 = BitVec.ofNat 64 r2 := by
    simp only [hu1_def, SymState.toState_getReg, sym0.res, RegFile.get, E.eval, BinOp.eval,
      hi, bit, d, sh40, sh24, hc2_bv]
    apply BitVec.eq_of_toNat_eq
    rw [rv64_remu_toNat _ _ hDne, bv_ofNat_toNat_of_lt hc2_64, bv_ofNat_toNat_of_lt hD64,
      bv_ofNat_toNat_of_lt hr2_64]
  have hu1_x6 : u1.getReg .x6 = BitVec.ofNat 64 q2 := by
    simp only [hu1_def, SymState.toState_getReg, sym0.res, RegFile.get, E.eval, BinOp.eval,
      hi, bit, d, sh40, sh24, hc2_bv]
    apply BitVec.eq_of_toNat_eq
    rw [rv64_divu_toNat _ _ hDne, bv_ofNat_toNat_of_lt hc2_64, bv_ofNat_toNat_of_lt hD64,
      bv_ofNat_toNat_of_lt hq2_64]
  have hu1_x10 : u1.getReg .x10 = nodeLo0 nd := (hreg0 .x10 (by decide)).trans lo
  have hu1_x11 : u1.getReg .x11 = nodeLo1 nd := (hreg0 .x11 (by decide)).trans hi
  have hu1_x13 : u1.getReg .x13 = BitVec.ofNat 64 D := (hreg0 .x13 (by decide)).trans d
  have hsub1 : CodeAt im (pc + 20#64) blk1 := by
    simpa [blk1] using CodeAt.sub h 5 8 (by decide)
  have hst1 := symRun_safe_reloc sym1 indep1 hsub1 u1 hu1_pc (by simp [obligsSafe, sym1.res, obligAllSafe])
  set u2 := sym1.res.st.toState u1 (sym1.res.pc.eval u1 + ((pc + 20#64) - 0x1000#64)) with hu2_def
  have hu2_pc : u2.pc = pc + 52#64 := by
    simp only [hu2_def, SymState.toState_pc, sym1.res, E.eval]
    exact bv_reloc_off pc 20#64 _ 52#64 rfl
  have hreg1 : RegsPreserved [.x5, .x7] u1 u2 := SymState.regsPreserved pres1 u1 _
  have hmem1 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil mem1 u1 _
  have hv1_bv : ((BitVec.ofNat 64 r2 <<< 44) + ((nodeLo1 nd <<< 40) >>> 20)) +
      (nodeLo0 nd >>> 44) = BitVec.ofNat 64 v1 := by
    apply BitVec.eq_of_toNat_eq
    have hmid : r2 * 2 ^ 44 + ((nodeLo1 nd).toNat % 2 ^ 24) * 2 ^ 20 < 2 ^ 64 :=
      lt_of_le_of_lt (Nat.le_add_right _ _) hv1_64
    rw [BitVec.toNat_add, BitVec.toNat_add, bv_shl_toNat _ 44 (by decide),
      bv_shl_shr_toNat' _ 40 20 (by decide) (by decide), bv_shr_toNat _ 44,
      bv_ofNat_toNat_of_lt hr2_64, Nat.mod_eq_of_lt hr2_lt,
      Nat.mod_eq_of_lt hmid, Nat.mod_eq_of_lt hv1_64, bv_ofNat_toNat_of_lt hv1_64]
  have hu2_x5 : u2.getReg .x5 = BitVec.ofNat 64 r1 := by
    simp only [hu2_def, SymState.toState_getReg, sym1.res, RegFile.get, E.eval, BinOp.eval,
      hu1_x5, hu1_x10, hu1_x11, hu1_x13, sh44, sh40, sh20, hv1_bv]
    apply BitVec.eq_of_toNat_eq
    rw [rv64_remu_toNat _ _ hDne, bv_ofNat_toNat_of_lt hv1_64, bv_ofNat_toNat_of_lt hD64,
      bv_ofNat_toNat_of_lt hr1_64]
  have hu2_x7 : u2.getReg .x7 = BitVec.ofNat 64 q1 := by
    simp only [hu2_def, SymState.toState_getReg, sym1.res, RegFile.get, E.eval, BinOp.eval,
      hu1_x5, hu1_x10, hu1_x11, hu1_x13, sh44, sh40, sh20, hv1_bv]
    apply BitVec.eq_of_toNat_eq
    rw [rv64_divu_toNat _ _ hDne, bv_ofNat_toNat_of_lt hv1_64, bv_ofNat_toNat_of_lt hD64,
      bv_ofNat_toNat_of_lt hq1_64]
  have hu2_x6 : u2.getReg .x6 = BitVec.ofNat 64 q2 := (hreg1 .x6 (by decide)).trans hu1_x6
  have hu2_x10 : u2.getReg .x10 = nodeLo0 nd := (hreg1 .x10 (by decide)).trans hu1_x10
  have hu2_x13 : u2.getReg .x13 = BitVec.ofNat 64 D := (hreg1 .x13 (by decide)).trans hu1_x13
  have hsub2 : CodeAt im (pc + 52#64) blk2 := by
    simpa [blk2] using CodeAt.sub h 13 6 (by decide)
  have hst2 := symRun_safe_reloc sym2 indep2 hsub2 u2 hu2_pc (by simp [obligsSafe, sym2.res, obligAllSafe])
  set u3 := sym2.res.st.toState u2 (sym2.res.pc.eval u2 + ((pc + 52#64) - 0x1000#64)) with hu3_def
  have hu3_pc : u3.pc = pc + 76#64 := by
    simp only [hu3_def, SymState.toState_pc, sym2.res, E.eval]
    exact bv_reloc_off pc 52#64 _ 76#64 rfl
  have hreg2 : RegsPreserved [.x5, .x10, .x12] u2 u3 := SymState.regsPreserved pres2 u2 _
  have hmem2 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil mem2 u2 _
  have hv0_bv : (BitVec.ofNat 64 r1 <<< 44) + ((nodeLo0 nd <<< 20) >>> 20) = BitVec.ofNat 64 v0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_shl_toNat _ 44 (by decide),
      bv_shl_shr_toNat' _ 20 20 (by decide) (by decide),
      bv_ofNat_toNat_of_lt hr1_64, Nat.mod_eq_of_lt hr1_lt,
      Nat.sub_self, pow_zero, Nat.mul_one,
      Nat.mod_eq_of_lt hv0_64, bv_ofNat_toNat_of_lt hv0_64]
  have hu3_x10 : u3.getReg .x10 = BitVec.ofNat 64 q0 := by
    simp only [hu3_def, SymState.toState_getReg, sym2.res, RegFile.get, E.eval, BinOp.eval,
      hu2_x5, hu2_x10, hu2_x13, sh44, sh20, hv0_bv]
    apply BitVec.eq_of_toNat_eq
    rw [rv64_divu_toNat _ _ hDne, bv_ofNat_toNat_of_lt hv0_64, bv_ofNat_toNat_of_lt hD64,
      bv_ofNat_toNat_of_lt hq0_64]
  have hu3_x12 : u3.getReg .x12 = BitVec.ofNat 64 r0 := by
    simp only [hu3_def, SymState.toState_getReg, sym2.res, RegFile.get, E.eval, BinOp.eval,
      hu2_x5, hu2_x10, hu2_x13, sh44, sh20, hv0_bv]
    apply BitVec.eq_of_toNat_eq
    rw [rv64_remu_toNat _ _ hDne, bv_ofNat_toNat_of_lt hv0_64, bv_ofNat_toNat_of_lt hD64,
      bv_ofNat_toNat_of_lt hr0_64]
  have hu3_x6 : u3.getReg .x6 = BitVec.ofNat 64 q2 := (hreg2 .x6 (by decide)).trans hu2_x6
  have hu3_x7 : u3.getReg .x7 = BitVec.ofNat 64 q1 := (hreg2 .x7 (by decide)).trans hu2_x7
  have hsub3 : CodeAt im (pc + 76#64) blk3 := by
    simpa [blk3] using CodeAt.sub h 19 5 (by decide)
  have hst3 := symRun_safe_reloc sym3 indep3 hsub3 u3 hu3_pc (by simp [obligsSafe, sym3.res, obligAllSafe])
  set u4 := sym3.res.st.toState u3 (sym3.res.pc.eval u3 + ((pc + 76#64) - 0x1000#64)) with hu4_def
  have hu4_pc : u4.pc = pc + BitVec.ofNat 64 (4 * 24) := by
    simp only [hu4_def, SymState.toState_pc, sym3.res, E.eval]
    exact bv_reloc_off pc 76#64 _ (BitVec.ofNat 64 (4 * 24)) rfl
  have hreg3 : RegsPreserved [.x7, .x10, .x11] u3 u4 := SymState.regsPreserved pres3 u3 _
  have hmem3 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil mem3 u3 _
  have hu4_x10 : u4.getReg .x10 = BitVec.ofNat 64 (auth0Strip l nd).1 := by
    simp only [hu4_def, SymState.toState_getReg, sym3.res, RegFile.get, E.eval, BinOp.eval,
      hu3_x7, hu3_x10, sh44, auth0Strip, ← hD_def, hQ_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt hq0_64, bv_shl_toNat _ 44 (by decide),
      bv_ofNat_toNat_of_lt hq1_64, BitVec.toNat_ofNat]
    exact pack_lo_nat q0 q1 q2
  have hu4_x11 : u4.getReg .x11 = BitVec.ofNat 64 ((auth0Strip l nd).1 / 2 ^ 64) := by
    simp only [hu4_def, SymState.toState_getReg, sym3.res, RegFile.get, E.eval, BinOp.eval,
      hu3_x6, hu3_x7, sh24, sh20, auth0Strip, ← hD_def, hQ_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_shl_toNat _ 24 (by decide), bv_shr_toNat _ 20,
      bv_ofNat_toNat_of_lt hq2_64, bv_ofNat_toNat_of_lt hq1_64,
      Nat.mod_eq_of_lt hq2_lt, BitVec.toNat_ofNat]
    exact pack_hi_nat q0 q1 q2 hq0_lt
  have hu4_x12 : u4.getReg .x12 = BitVec.ofNat 64 (auth0Strip l nd).2 := by
    rw [hreg3 .x12 (by decide), hu3_x12, auth0Strip, ← hD_def, hR_eq]
  have hret := SafeSteps.of_ret h 24 rfl u4 hu4_pc
  have hx1 : u4.getReg .x1 = s.getReg .x1 :=
    (hreg3 .x1 (by decide)).trans ((hreg2 .x1 (by decide)).trans
      ((hreg1 .x1 (by decide)).trans (hreg0 .x1 (by decide))))
  have hreg01 : RegsPreserved callerClob s u2 := hreg0.trans hreg1 (by decide) (by decide)
  have hreg23 : RegsPreserved callerClob u2 u4 := hreg2.trans hreg3 (by decide) (by decide)
  have hregAll : RegsPreserved callerClob s u4 := hreg01.trans hreg23 (fun _ hx => hx) (fun _ hx => hx)
  have hsteps : SafeSteps im s 25 43 (u4.setPC (u4.getReg .x1 &&& ~~~1#64)) :=
    SafeSteps.of_eq (((hst0.trans hst1).trans hst2).trans hst3 |>.trans hret)
      (by simp [sym0.res, sym1.res, sym2.res, sym3.res])
      (by simp [sym0.res, sym1.res, sym2.res, sym3.res])
  refine ⟨u4.setPC (u4.getReg .x1 &&& ~~~1#64), 25, 43, by decide, by decide, hsteps,
    ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · change u4.getReg .x1 &&& ~~~1#64 = s.getReg .x1 &&& ~~~1#64
    rw [hx1]
  · intro r hr
    rw [MachineState.getReg_setPC]
    exact hregAll r hr
  · intro a _
    rw [MachineState.getMem_setPC, hmem3, hmem2, hmem1, hmem0]
  · rw [MachineState.getReg_setPC]; exact hu4_x10
  · rw [MachineState.getReg_setPC]; exact hu4_x11
  · rw [MachineState.getReg_setPC]; exact hu4_x12
theorem carry_run {im : Image} {pc : Word} (h : CodeAt im pc carryCode)
    (s : MachineState) (nd : Node) (l : Nat) (hl : l < 4) (hp : s.pc = pc)
    (lo : s.getReg .x10 = nodeLo0 nd) (hi : s.getReg .x11 = nodeLo1 nd)
    (bit : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd)) (d : s.getReg .x13 = BitVec.ofNat 64 (htCarryT l)) :
    ∃ t k c, k ≤ 512 ∧ c ≤ 512 ∧ Steps im s k c t ∧ Ret s t callerClob [] ∧
      t.getReg .x10 = BitVec.ofNat 64 (auth0Strip l nd).1 ∧ t.getReg .x11 = BitVec.ofNat 64 ((auth0Strip l nd).1 / 2^64) ∧ t.getReg .x12 = BitVec.ofNat 64 (auth0Strip l nd).2 := by
  obtain ⟨t, k, c, hk, hc, hs, hret, h10, h11, h12⟩ := carry_run_safe h s nd l hl hp lo hi bit d
  exact ⟨t, k, c, hk, hc, hs.toSteps, hret, h10, h11, h12⟩
end ShrincsGolfCandidate.S2769.Machine
