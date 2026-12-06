import ShrincsGolfCandidate.F5_2871.Machine.SigCodecHelpers
import ShrincsGolfCandidate.F5d.DenseEvalProof

/-!
# F5_2871 `pstub`: the simplex counter field of the signature tail (`PackSigStub.lean`, `S = 2,843 B`)

The packer stub `SG_CODE_pstub` (74 words at `SG_PC_pstub = 0x2c10`, called by `pack_sig[174]`) turns the tail
limbs `N` (the `salt ++ remMid` part, already in `ADDR_TAIL`) into
`ctrField c0 c1 c2 c3 + CTR_LIMIT * N` (`Wire.ctrField`, simplex counters with the encoder clamp):
- words `0..22`: `s5 := ra`; for each layer `l` the counter `c_l` from `ADDR_CTRS + 8 l`, its bucket
  `q_l = c_l / step l` (`s0..s3`) and its remainder `c_l % step l` (`a2..a5`);
- words `23..48`: the bars `S1 = q0 + q1 + 1`, `S2 = S1 + q2 + 1`, `S3 = S2 + q3 + 1` and the rank
  `q0 + C(S1, 2) + C(S2, 3) + C(S3, 4)` (closed forms with `mul` and `divu`);
- words `49..51`: the clamp `S3 < 76 ? rank : 0` (`Simplex.rankTotal`);
- words `52..71`: five `muladd_u32` calls (`simplexCard`, `step 3`, `step 2`, `step 1`, `step 0`);
- words `72..73`: `a1 := 0`, return through `s5`.

Exports `pstubClob` and `pstub_spec`.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.SigCodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Simplex
open ShrincsGolfCandidate.F5_2871.Wire
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub
open ShrincsGolfCandidate.F5d.DenseEval

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Blocks of `SG_CODE_pstub` -/

def stBlk (i n : Nat) : List (BitVec 32) := (SG_CODE_pstub.drop i).take n

theorem stCode (i n : Nat) (h : i + n ≤ 74) :
    CodeAt signImage (SG_PC_pstub + BitVec.ofNat 64 (4 * i)) (stBlk i n) :=
  CodeAt.sub codeAt_SG_pstub i n (by simpa [show SG_CODE_pstub.length = 74 from rfl] using h)

shrincs_block stSymA := symRun {} (stBlk 0 23) 0x1000#64 30
shrincs_block stSymB := symRun {} (stBlk 23 6) 0x1000#64 10
shrincs_block stSymC := symRun {} (stBlk 29 20) 0x1000#64 25
shrincs_block stSymD := symRun {} (stBlk 49 2) 0x1000#64 5
shrincs_block stSymZ := symRun {} (stBlk 51 1) 0x1000#64 3
shrincs_block stSymM0 := symRun {} (stBlk 52 3) 0x1000#64 5
shrincs_block stSymM1 := symRun {} (stBlk 56 3) 0x1000#64 5
shrincs_block stSymM2 := symRun {} (stBlk 60 3) 0x1000#64 5
shrincs_block stSymM3 := symRun {} (stBlk 64 3) 0x1000#64 5
shrincs_block stSymM4 := symRun {} (stBlk 68 3) 0x1000#64 5
shrincs_block stSymF := symRun {} (stBlk 72 1) 0x1000#64 3

theorem stIndepA : allPcIndep (stBlk 0 23) = true := by decide
theorem stIndepB : allPcIndep (stBlk 23 6) = true := by decide
theorem stIndepC : allPcIndep (stBlk 29 20) = true := by decide
theorem stIndepD : allPcIndep (stBlk 49 2) = true := by decide
theorem stIndepZ : allPcIndep (stBlk 51 1) = true := by decide
theorem stIndepM0 : allPcIndep (stBlk 52 3) = true := by decide
theorem stIndepM1 : allPcIndep (stBlk 56 3) = true := by decide
theorem stIndepM2 : allPcIndep (stBlk 60 3) = true := by decide
theorem stIndepM3 : allPcIndep (stBlk 64 3) = true := by decide
theorem stIndepM4 : allPcIndep (stBlk 68 3) = true := by decide
theorem stIndepF : allPcIndep (stBlk 72 1) = true := by decide

theorem stMemNilA : stSymA.res.st.mem = [] := rfl
theorem stMemNilB : stSymB.res.st.mem = [] := rfl
theorem stMemNilC : stSymC.res.st.mem = [] := rfl
theorem stMemNilD : stSymD.res.st.mem = [] := rfl
theorem stMemNilZ : stSymZ.res.st.mem = [] := rfl
theorem stMemNilM0 : stSymM0.res.st.mem = [] := rfl
theorem stMemNilM1 : stSymM1.res.st.mem = [] := rfl
theorem stMemNilM2 : stSymM2.res.st.mem = [] := rfl
theorem stMemNilM3 : stSymM3.res.st.mem = [] := rfl
theorem stMemNilM4 : stSymM4.res.st.mem = [] := rfl
theorem stMemNilF : stSymF.res.st.mem = [] := rfl

/-! ### Word arithmetic on small naturals -/

theorem pst_add (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]

theorem pst_mul (a b : Nat) : BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_mod_mod]

theorem pst_dec (a k : Nat) (hk : k ≤ a) (hk64 : k < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 (2 ^ 64 - k) = BitVec.ofNat 64 (a - k) := by
  rw [pst_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  rw [show a + (2 ^ 64 - k) = (a - k) + 2 ^ 64 by omega, Nat.add_mod_right]

theorem pst_srl1 (a : Nat) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a >>> ((BitVec.ofNat 64 1).toNat % 64) = BitVec.ofNat 64 (a / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt ha, show (BitVec.ofNat 64 1).toNat % 64 = 1 from rfl,
    Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem pst_choose2 (n : Nat) : n.choose 2 = (n - 1) * n / 2 := by
  rw [Nat.choose_two_right, Nat.mul_comm]

theorem pst_choose3 (n : Nat) : n.choose 3 = (n - 1) * n * (n - 2) / 6 := by
  rw [Nat.choose_eq_descFactorial_div_factorial, show (3 : Nat).factorial = 6 from rfl]
  congr 1
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.mul_one]
  ring

theorem pst_choose4 (n : Nat) : n.choose 4 = (n - 1) * n * (n - 2) * (n - 3) / 24 := by
  rw [Nat.choose_eq_descFactorial_div_factorial, show (4 : Nat).factorial = 24 from rfl]
  congr 1
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.mul_one]
  ring

/-- The machine form of the rank: `q0 + C(S1, 2) + C(S2, 3) + C(S3, 4)` with the bars `S1, S2, S3`. -/
theorem pst_rankNat (q0 q1 q2 q3 : Nat) :
    rankNat q0 q1 q2 q3 =
      q0 + (q0 + q1 + 1 - 1) * (q0 + q1 + 1) / 2 +
        (q0 + q1 + 1 + q2 + 1 - 1) * (q0 + q1 + 1 + q2 + 1) * (q0 + q1 + 1 + q2 + 1 - 2) / 6 +
        (q0 + q1 + 1 + q2 + 1 + q3 + 1 - 1) * (q0 + q1 + 1 + q2 + 1 + q3 + 1) *
          (q0 + q1 + 1 + q2 + 1 + q3 + 1 - 2) * (q0 + q1 + 1 + q2 + 1 + q3 + 1 - 3) / 24 := by
  unfold rankNat
  dsimp only
  rw [pst_choose2, pst_choose3, pst_choose4]

theorem pst_bucket_le (c U : Nat) (hc : c < 2 ^ 23) (hU : 65056 ≤ U) : c / U ≤ 128 := by
  have h1 : c / U ≤ c / 65056 := Nat.div_le_div_left hU (by decide)
  have h2 : c / 65056 ≤ (2 ^ 23 - 1) / 65056 := Nat.div_le_div_right (by omega)
  have h3 : (2 ^ 23 - 1) / 65056 = 128 := by decide
  omega

theorem pst_prod2 (n : Nat) (h : n ≤ 600) : (n - 1) * n < 2 ^ 64 := by
  have : (n - 1) * n ≤ 600 * 600 := Nat.mul_le_mul (by omega) h
  omega

theorem pst_prod3 (n : Nat) (h : n ≤ 600) : (n - 1) * n * (n - 2) < 2 ^ 64 := by
  have : (n - 1) * n * (n - 2) ≤ 600 * 600 * 600 :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) h) (by omega)
  omega

theorem pst_prod4 (n : Nat) (h : n ≤ 600) : (n - 1) * n * (n - 2) * (n - 3) < 2 ^ 64 := by
  have : (n - 1) * n * (n - 2) * (n - 3) ≤ 600 * 600 * 600 * 600 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) h) (by omega)) (by omega)
  omega

/-- The clamp of the machine equals the total rank of `Simplex`. -/
theorem pst_clamp (q0 q1 q2 q3 : Nat) :
    (if q0 + q1 + 1 + q2 + 1 + q3 + 1 < 76 then rankNat q0 q1 q2 q3 else 0) = rankTotal q0 q1 q2 q3 := by
  unfold rankTotal
  by_cases h : q0 + q1 + q2 + q3 ≤ Kq
  · rw [if_pos h, if_pos (by change q0 + q1 + q2 + q3 ≤ 72 at h; omega)]
  · rw [if_neg h, if_neg (by change ¬ q0 + q1 + q2 + q3 ≤ 72 at h; omega)]

/-- Horner form of the five `muladd_u32` calls. -/
theorem pst_horner (c0 c1 c2 c3 N : Nat) :
    ((((N * simplexCard + rankTotal (c0 / 65056) (c1 / 86838) (c2 / 69178) (c3 / 65757)) * 65757 +
      c3 % 65757) * 69178 + c2 % 69178) * 86838 + c1 % 86838) * 65056 + c0 % 65056 =
      ctrField c0 c1 c2 c3 + CTR_LIMIT * N := by
  unfold ctrField
  change _ = c0 % 65056 + 65056 * (c1 % 86838 + 86838 * (c2 % 69178 + 69178 *
    (c3 % 65757 + 65757 * rankTotal (c0 / 65056) (c1 / 86838) (c2 / 69178) (c3 / 65757)))) +
    32970486588544674571996800 * N
  simp only [simplexCard]
  ring

/-! ### The stub -/

def pstubClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x18, .x19, .x21, .x28, .x29, .x30]

/-- One `muladd_u32` call from word `j` (`jal ra, muladd_u32`) back to word `j + 1`. -/
theorem pst_call (v : MachineState) (j : Nat) (w : BitVec 32) (off : BitVec 21)
    (hw : SG_CODE_pstub[j]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (hpc : v.pc = SG_PC_pstub + BitVec.ofNat 64 (4 * j))
    (htgt : SG_PC_pstub + BitVec.ofNat 64 (4 * j) + signExtend21 off = 0x166c#64)
    (hret : (SG_PC_pstub + BitVec.ofNat 64 (4 * j) + 4#64) &&& ~~~1#64 = SG_PC_pstub + BitVec.ofNat 64 (4 * (j + 1)))
    (N D addend : Nat) (hD0 : 0 < D) (hD : D < 2 ^ 32) (hadd : addend < D)
    (h10 : v.getReg .x10 = BitVec.ofNat 64 D) (h11 : v.getReg .x11 = BitVec.ofNat 64 addend)
    (htail : TailLimbsHold v N) :
    ∃ t, Steps signImage v 331 439 t ∧ t.pc = SG_PC_pstub + BitVec.ofNat 64 (4 * (j + 1)) ∧
      TailLimbsHold t (N * D + addend) ∧ RegsPreserved (.x1 :: muladdClob) v t ∧
      MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288)] v t := by
  have hf : fetch signImage v = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at codeAt_SG_pstub j w hw v hpc]; exact hdec
  have hj := Steps.of_jal_ra hf
  set v1 := (v.setReg .x1 (v.pc + 4#64)).setPC (v.pc + signExtend21 off) with hv1
  have hv1_pc : v1.pc = 0x166c#64 := by
    change v.pc + signExtend21 off = _; rw [hpc]; exact htgt
  obtain ⟨t, hst, htpc, httail, hreg, hmem⟩ :=
    muladdU32_spec codeAt_SG_muladd_u32 v1 hv1_pc N D addend hD0 hD hadd
      (by rw [hv1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact h10)
      (by rw [hv1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact h11)
      (fun k => by rw [hv1, MachineState.getMem_setPC, MachineState.getMem_setReg]; exact htail k)
  refine ⟨t, Steps.of_eq (hj.trans hst) rfl rfl, ?_, httail, ?_, ?_⟩
  · rw [htpc, hv1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]; exact hret
  · intro r hr
    have hr1 : r ≠ .x1 := fun h => hr (by simp [h])
    rw [hreg r (fun hm => hr (List.mem_cons_of_mem _ hm)), hv1, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ hr1.symm]
  · intro a ha
    rw [hmem a ha, hv1, MachineState.getMem_setPC, MachineState.getMem_setReg]

theorem pst_dec1 (a : Nat) (h : 1 ≤ a) :
    BitVec.ofNat 64 a + 18446744073709551615#64 = BitVec.ofNat 64 (a - 1) := pst_dec a 1 h (by decide)
theorem pst_dec2 (a : Nat) (h : 2 ≤ a) :
    BitVec.ofNat 64 a + 18446744073709551614#64 = BitVec.ofNat 64 (a - 2) := pst_dec a 2 h (by decide)
theorem pst_dec3 (a : Nat) (h : 3 ≤ a) :
    BitVec.ofNat 64 a + 18446744073709551613#64 = BitVec.ofNat 64 (a - 3) := pst_dec a 3 h (by decide)

theorem pst_regs_trans {l1 l2 L : List Reg} {s t v : MachineState}
    (h1 : RegsPreserved l1 s t) (h2 : RegsPreserved l2 t v)
    (hl1 : ∀ r ∈ l1, r ∈ L) (hl2 : ∀ r ∈ l2, r ∈ L) : RegsPreserved L s v := fun r hr => by
  rw [h2 r (fun hm => hr (hl2 r hm)), h1 r (fun hm => hr (hl1 r hm))]

theorem pst_tail_of_eq {s t : MachineState} {N : Nat} (h : ∀ a, t.getMem a = s.getMem a)
    (ht : TailLimbsHold s N) : TailLimbsHold t N := fun k => by rw [h]; exact ht k

/-- Words `0..48`: buckets, remainders and the unclamped rank. -/
theorem pst_head (u : MachineState) (hpc : u.pc = SG_PC_pstub) (c0 c1 c2 c3 : Nat)
    (hc0 : c0 < 2 ^ 23) (hc1 : c1 < 2 ^ 23) (hc2 : c2 < 2 ^ 23) (hc3 : c3 < 2 ^ 23)
    (hm0 : u.getMem 4288#64 = BitVec.ofNat 64 c0) (hm1 : u.getMem 4296#64 = BitVec.ofNat 64 c1)
    (hm2 : u.getMem 4304#64 = BitVec.ofNat 64 c2) (hm3 : u.getMem 4312#64 = BitVec.ofNat 64 c3) :
    ∃ v, Steps signImage u 49 97 v ∧ v.pc = SG_PC_pstub + BitVec.ofNat 64 (4 * 49) ∧
      v.getReg .x8 = BitVec.ofNat 64 (rankNat (c0 / 65056) (c1 / 86838) (c2 / 69178) (c3 / 65757)) ∧
      v.getReg .x19 = BitVec.ofNat 64 (c0 / 65056 + c1 / 86838 + 1 + c2 / 69178 + 1 + c3 / 65757 + 1) ∧
      v.getReg .x12 = BitVec.ofNat 64 (c0 % 65056) ∧ v.getReg .x13 = BitVec.ofNat 64 (c1 % 86838) ∧
      v.getReg .x14 = BitVec.ofNat 64 (c2 % 69178) ∧ v.getReg .x15 = BitVec.ofNat 64 (c3 % 65757) ∧
      v.getReg .x21 = u.getReg .x1 ∧
      RegsPreserved [.x5, .x6, .x8, .x9, .x12, .x13, .x14, .x15, .x18, .x19, .x21, .x28] u v ∧
      ∀ a, v.getMem a = u.getMem a := by
  have hq0 := pst_bucket_le c0 65056 hc0 (by decide)
  have hq1 := pst_bucket_le c1 86838 hc1 (by decide)
  have hq2 := pst_bucket_le c2 69178 hc2 (by decide)
  have hq3 := pst_bucket_le c3 65757 hc3 (by decide)
  -- words 0..22
  have hstA := symRun_reloc stSymA stIndepA (stCode 0 23 (by decide)) u (by rw [hpc]; decide)
    (by simp only [Result.obligs, stSymA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval])
  set u1 := stSymA.res.st.toState u (stSymA.res.pc.eval u + ((SG_PC_pstub + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hu1
  have hu1_pc : u1.pc = SG_PC_pstub + BitVec.ofNat 64 (4 * 23) := by
    rw [hu1, SymState.toState_pc]; simp only [stSymA.res, E.eval]; decide
  have hregA : RegsPreserved [.x5, .x8, .x9, .x12, .x13, .x14, .x15, .x18, .x19, .x21, .x28] u u1 :=
    SymState.regsPreserved (by decide) u _
  have hmemA : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil stMemNilA u _
  have hA8 : u1.getReg .x8 = BitVec.ofNat 64 (c0 / 65056) := by
    rw [hu1, SymState.toState_getReg]; simp only [stSymA.res, RegFile.get, E.eval, BinOp.eval]
    rw [hm0]; exact rv64_divu_ofNat c0 65056 (by omega) (by decide) (by decide)
  have hA12 : u1.getReg .x12 = BitVec.ofNat 64 (c0 % 65056) := by
    rw [hu1, SymState.toState_getReg]; simp only [stSymA.res, RegFile.get, E.eval, BinOp.eval]
    rw [hm0]; exact rv64_remu_ofNat c0 65056 (by omega) (by decide) (by decide)
  have hA9 : u1.getReg .x9 = BitVec.ofNat 64 (c1 / 86838) := by
    rw [hu1, SymState.toState_getReg]; simp only [stSymA.res, RegFile.get, E.eval, BinOp.eval]
    rw [hm1]; exact rv64_divu_ofNat c1 86838 (by omega) (by decide) (by decide)
  have hA13 : u1.getReg .x13 = BitVec.ofNat 64 (c1 % 86838) := by
    rw [hu1, SymState.toState_getReg]; simp only [stSymA.res, RegFile.get, E.eval, BinOp.eval]
    rw [hm1]; exact rv64_remu_ofNat c1 86838 (by omega) (by decide) (by decide)
  have hA18 : u1.getReg .x18 = BitVec.ofNat 64 (c2 / 69178) := by
    rw [hu1, SymState.toState_getReg]; simp only [stSymA.res, RegFile.get, E.eval, BinOp.eval]
    rw [hm2]; exact rv64_divu_ofNat c2 69178 (by omega) (by decide) (by decide)
  have hA14 : u1.getReg .x14 = BitVec.ofNat 64 (c2 % 69178) := by
    rw [hu1, SymState.toState_getReg]; simp only [stSymA.res, RegFile.get, E.eval, BinOp.eval]
    rw [hm2]; exact rv64_remu_ofNat c2 69178 (by omega) (by decide) (by decide)
  have hA19 : u1.getReg .x19 = BitVec.ofNat 64 (c3 / 65757) := by
    rw [hu1, SymState.toState_getReg]; simp only [stSymA.res, RegFile.get, E.eval, BinOp.eval]
    rw [hm3]; exact rv64_divu_ofNat c3 65757 (by omega) (by decide) (by decide)
  have hA15 : u1.getReg .x15 = BitVec.ofNat 64 (c3 % 65757) := by
    rw [hu1, SymState.toState_getReg]; simp only [stSymA.res, RegFile.get, E.eval, BinOp.eval]
    rw [hm3]; exact rv64_remu_ofNat c3 65757 (by omega) (by decide) (by decide)
  have hA21 : u1.getReg .x21 = u.getReg .x1 := by
    rw [hu1, SymState.toState_getReg]; simp only [stSymA.res, RegFile.get, E.eval, BinOp.eval]
  -- words 23..28
  have hstB := symRun_reloc stSymB stIndepB (stCode 23 6 (by decide)) u1 hu1_pc
    (by simp [Result.obligs, stSymB.res, Oblig.all])
  set u2 := stSymB.res.st.toState u1 (stSymB.res.pc.eval u1 + ((SG_PC_pstub + BitVec.ofNat 64 (4 * 23)) - 0x1000#64)) with hu2
  have hu2_pc : u2.pc = SG_PC_pstub + BitVec.ofNat 64 (4 * 29) := by
    rw [hu2, SymState.toState_pc]; simp only [stSymB.res, E.eval]; decide
  have hregB : RegsPreserved [.x9, .x18, .x19] u1 u2 := SymState.regsPreserved (by decide) u1 _
  have hmemB : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil stMemNilB u1 _
  obtain ⟨S1, hS1⟩ : ∃ x, x = c0 / 65056 + c1 / 86838 + 1 := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ x, x = S1 + c2 / 69178 + 1 := ⟨_, rfl⟩
  obtain ⟨S3, hS3⟩ : ∃ x, x = S2 + c3 / 65757 + 1 := ⟨_, rfl⟩
  have hB9 : u2.getReg .x9 = BitVec.ofNat 64 S1 := by
    rw [hu2, SymState.toState_getReg]; simp only [stSymB.res, RegFile.get, E.eval, BinOp.eval, hA8, hA9]
    rw [pst_add, pst_add, hS1]
  have hB18 : u2.getReg .x18 = BitVec.ofNat 64 S2 := by
    rw [hu2, SymState.toState_getReg]; simp only [stSymB.res, RegFile.get, E.eval, BinOp.eval, hA8, hA9, hA18]
    rw [pst_add, pst_add, pst_add, pst_add, hS2, hS1]
  have hB19 : u2.getReg .x19 = BitVec.ofNat 64 S3 := by
    rw [hu2, SymState.toState_getReg]; simp only [stSymB.res, RegFile.get, E.eval, BinOp.eval, hA8, hA9, hA18, hA19]
    rw [pst_add, pst_add, pst_add, pst_add, pst_add, pst_add, hS3, hS2, hS1]
  have hB8 : u2.getReg .x8 = BitVec.ofNat 64 (c0 / 65056) := by rw [hregB .x8 (by decide), hA8]
  -- words 29..48
  have hstC := symRun_reloc stSymC stIndepC (stCode 29 20 (by decide)) u2 hu2_pc
    (by simp [Result.obligs, stSymC.res, Oblig.all])
  set u3 := stSymC.res.st.toState u2 (stSymC.res.pc.eval u2 + ((SG_PC_pstub + BitVec.ofNat 64 (4 * 29)) - 0x1000#64)) with hu3
  have hu3_pc : u3.pc = SG_PC_pstub + BitVec.ofNat 64 (4 * 49) := by
    rw [hu3, SymState.toState_pc]; simp only [stSymC.res, E.eval]; decide
  have hregC : RegsPreserved [.x5, .x6, .x8] u2 u3 := SymState.regsPreserved (by decide) u2 _
  have hmemC : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil stMemNilC u2 _
  have h1 : 1 ≤ S1 := by omega
  have h2 : 2 ≤ S2 := by omega
  have h3 : 3 ≤ S3 := by omega
  have hS3le : S3 ≤ 600 := by omega
  have hC8 : u3.getReg .x8 = BitVec.ofNat 64 (rankNat (c0 / 65056) (c1 / 86838) (c2 / 69178) (c3 / 65757)) := by
    rw [hu3, SymState.toState_getReg]
    simp only [stSymC.res, RegFile.get, E.eval, BinOp.eval, hB8, hB9, hB18, hB19]
    rw [pst_dec1 S1 h1, pst_dec1 S2 (by omega), pst_dec2 S2 h2, pst_dec1 S3 (by omega), pst_dec2 S3 (by omega),
      pst_dec3 S3 h3]
    simp only [pst_mul]
    rw [pst_srl1 _ (pst_prod2 S1 (by omega)),
      rv64_divu_ofNat _ 6 (pst_prod3 S2 (by omega)) (by decide) (by decide),
      rv64_divu_ofNat _ 24 (pst_prod4 S3 hS3le) (by decide) (by decide)]
    simp only [pst_add]
    rw [pst_rankNat, ← hS1, ← hS2, ← hS3]
  refine ⟨u3, Steps.of_eq ((hstA.trans hstB).trans hstC) (by simp [stSymA.res, stSymB.res, stSymC.res])
      (by simp [stSymA.res, stSymB.res, stSymC.res]), hu3_pc, hC8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hregC .x19 (by decide), hB19, hS3, hS2, hS1]
  · rw [hregC .x12 (by decide), hregB .x12 (by decide), hA12]
  · rw [hregC .x13 (by decide), hregB .x13 (by decide), hA13]
  · rw [hregC .x14 (by decide), hregB .x14 (by decide), hA14]
  · rw [hregC .x15 (by decide), hregB .x15 (by decide), hA15]
  · rw [hregC .x21 (by decide), hregB .x21 (by decide), hA21]
  · exact pst_regs_trans (L := [.x5, .x6, .x8, .x9, .x12, .x13, .x14, .x15, .x18, .x19, .x21, .x28])
      (pst_regs_trans (L := [.x5, .x6, .x8, .x9, .x12, .x13, .x14, .x15, .x18, .x19, .x21, .x28]) hregA hregB
        (by decide) (by decide)) hregC (by decide) (by decide)
  · intro a; rw [hmemC, hmemB, hmemA]

/-- Words `49..51`: the clamp `S3 < 76 ? rank : 0` (`Simplex.rankTotal`). -/
theorem pst_clamp_run (v : MachineState) (hpc : v.pc = SG_PC_pstub + BitVec.ofNat 64 (4 * 49))
    (q0 q1 q2 q3 : Nat) (hq : q0 + q1 + q2 + q3 ≤ 600)
    (h8 : v.getReg .x8 = BitVec.ofNat 64 (rankNat q0 q1 q2 q3))
    (h19 : v.getReg .x19 = BitVec.ofNat 64 (q0 + q1 + 1 + q2 + 1 + q3 + 1)) :
    ∃ st cyc w, Steps signImage v st cyc w ∧ st ≤ 3 ∧ cyc ≤ 3 ∧
      w.pc = SG_PC_pstub + BitVec.ofNat 64 (4 * 52) ∧
      w.getReg .x8 = BitVec.ofNat 64 (rankTotal q0 q1 q2 q3) ∧
      RegsPreserved [.x6, .x8] v w ∧ ∀ a, w.getMem a = v.getMem a := by
  have hS3 : q0 + q1 + 1 + q2 + 1 + q3 + 1 < 2 ^ 64 := by omega
  have hstD := symRun_reloc stSymD stIndepD (stCode 49 2 (by decide)) v hpc
    (by simp [Result.obligs, stSymD.res, Oblig.all])
  set w1 := stSymD.res.st.toState v (stSymD.res.pc.eval v + ((SG_PC_pstub + BitVec.ofNat 64 (4 * 49)) - 0x1000#64)) with hw1
  have hregD : RegsPreserved [.x6] v w1 := SymState.regsPreserved (by decide) v _
  have hmemD : ∀ a, w1.getMem a = v.getMem a := SymState.memEq_of_nil stMemNilD v _
  have hw1_pc : w1.pc = if q0 + q1 + 1 + q2 + 1 + q3 + 1 < 76 then SG_PC_pstub + BitVec.ofNat 64 (4 * 52)
      else SG_PC_pstub + BitVec.ofNat 64 (4 * 51) := by
    rw [hw1, SymState.toState_pc]
    simp only [stSymD.res]
    rw [E_eval_ite]
    refine pc_branch SG_PC_pstub _ _ _ ?_ 49 52 51 _ _ rfl rfl
    simp only [CmpOp.eval, E.eval, h19]
    rw [bv_ofNat_ult hS3 (by decide), decide_eq_true_eq]
  by_cases hlt : q0 + q1 + 1 + q2 + 1 + q3 + 1 < 76
  · refine ⟨_, _, w1, hstD, by simp [stSymD.res], by simp [stSymD.res], by rw [hw1_pc, if_pos hlt], ?_,
      (SymState.regsPreserved (by decide) v _ : RegsPreserved [.x6, .x8] v w1), hmemD⟩
    rw [hregD .x8 (by decide), h8, ← pst_clamp, if_pos hlt]
  · have hw1_pc' : w1.pc = SG_PC_pstub + BitVec.ofNat 64 (4 * 51) := by rw [hw1_pc, if_neg hlt]
    have hstZ := symRun_reloc stSymZ stIndepZ (stCode 51 1 (by decide)) w1 hw1_pc'
      (by simp [Result.obligs, stSymZ.res, Oblig.all])
    set w2 := stSymZ.res.st.toState w1 (stSymZ.res.pc.eval w1 + ((SG_PC_pstub + BitVec.ofNat 64 (4 * 51)) - 0x1000#64)) with hw2
    have hregZ : RegsPreserved [.x8] w1 w2 := SymState.regsPreserved (by decide) w1 _
    have hmemZ : ∀ a, w2.getMem a = w1.getMem a := SymState.memEq_of_nil stMemNilZ w1 _
    refine ⟨_, _, w2, hstD.trans hstZ, by simp [stSymD.res, stSymZ.res], by simp [stSymD.res, stSymZ.res], ?_, ?_,
      pst_regs_trans (L := [.x6, .x8]) hregD hregZ (by decide) (by decide), fun a => by rw [hmemZ, hmemD]⟩
    · rw [hw2, SymState.toState_pc]; simp only [stSymZ.res, E.eval]; decide
    · rw [hw2, SymState.toState_getReg]; simp only [stSymZ.res, RegFile.get, E.eval]
      rw [← pst_clamp, if_neg hlt]

theorem pst_memo_trans {R : List (Nat × Nat)} {s t v : MachineState}
    (h1 : MemEqOutside R s t) (h2 : MemEqOutside R t v) : MemEqOutside R s v :=
  fun a ha => by rw [h2 a ha, h1 a ha]

theorem pst_memo_of_eq {R : List (Nat × Nat)} {s t : MachineState}
    (h : ∀ a, t.getMem a = s.getMem a) : MemEqOutside R s t := fun a _ => h a

/-- **The packer stub**: from `TailLimbsHold N` and the four counters at `ADDR_CTRS`, it leaves
`TailLimbsHold (ctrField c0 c1 c2 c3 + CTR_LIMIT * N)`, `a1 = 0`, and returns to `ra`. -/
theorem pstub_spec (u : MachineState) (hpc : u.pc = SG_PC_pstub) (c0 c1 c2 c3 N : Nat)
    (hc0 : c0 < 2 ^ 23) (hc1 : c1 < 2 ^ 23) (hc2 : c2 < 2 ^ 23) (hc3 : c3 < 2 ^ 23)
    (hm0 : u.getMem 4288#64 = BitVec.ofNat 64 c0) (hm1 : u.getMem 4296#64 = BitVec.ofNat 64 c1)
    (hm2 : u.getMem 4304#64 = BitVec.ofNat 64 c2) (hm3 : u.getMem 4312#64 = BitVec.ofNat 64 c3)
    (htail : TailLimbsHold u N) :
    ∃ st cyc t, Steps signImage u st cyc t ∧ st ≤ 1800 ∧ cyc ≤ 2400 ∧
      t.pc = u.getReg .x1 &&& ~~~1#64 ∧
      TailLimbsHold t (ctrField c0 c1 c2 c3 + CTR_LIMIT * N) ∧
      t.getReg .x11 = 0#64 ∧ RegsPreserved pstubClob u t ∧
      MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288)] u t := by
  obtain ⟨v, hstH, hv_pc, hv8, hv19, hv12, hv13, hv14, hv15, hv21, hregH, hmemH⟩ :=
    pst_head u hpc c0 c1 c2 c3 hc0 hc1 hc2 hc3 hm0 hm1 hm2 hm3
  have hq0 := pst_bucket_le c0 65056 hc0 (by decide)
  have hq1 := pst_bucket_le c1 86838 hc1 (by decide)
  have hq2 := pst_bucket_le c2 69178 hc2 (by decide)
  have hq3 := pst_bucket_le c3 65757 hc3 (by decide)
  obtain ⟨stK, cycK, w, hstK, hstK_le, hcycK_le, w_pc, hw8, hregK, hmemK⟩ :=
    pst_clamp_run v hv_pc (c0 / 65056) (c1 / 86838) (c2 / 69178) (c3 / 65757) (by omega) hv8 hv19
  have htailw : TailLimbsHold w N := pst_tail_of_eq hmemK (pst_tail_of_eq hmemH htail)
  have hrank := rankTotal_lt (c0 / 65056) (c1 / 86838) (c2 / 69178) (c3 / 65757)
  -- words 52..54: `a0 := 1282975`, `a1 := s0`; word 55: `jal ra, muladd_u32`
  have hstM0 := symRun_reloc stSymM0 stIndepM0 (stCode 52 3 (by decide)) w w_pc
    (by simp [Result.obligs, stSymM0.res, Oblig.all])
  set m0 := stSymM0.res.st.toState w (stSymM0.res.pc.eval w + ((SG_PC_pstub + BitVec.ofNat 64 (4 * 52)) - 0x1000#64)) with hm0
  have hm0_pc : m0.pc = SG_PC_pstub + BitVec.ofNat 64 (4 * 55) := by
    rw [hm0, SymState.toState_pc]; simp only [stSymM0.res, E.eval]; decide
  have hregM0 : RegsPreserved [.x10, .x11] w m0 := SymState.regsPreserved (by decide) w _
  have hmemM0 : ∀ a, m0.getMem a = w.getMem a := SymState.memEq_of_nil stMemNilM0 w _
  have hm0_10 : m0.getReg .x10 = BitVec.ofNat 64 1282975 := by
    rw [hm0, SymState.toState_getReg]; simp only [stSymM0.res, RegFile.get, E.eval, BinOp.eval]
  have hm0_11 : m0.getReg .x11 = BitVec.ofNat 64 (rankTotal (c0 / 65056) (c1 / 86838) (c2 / 69178) (c3 / 65757)) := by
    rw [hm0, SymState.toState_getReg]; simp only [stSymM0.res, RegFile.get, E.eval, BinOp.eval, hw8, BitVec.add_zero]
  obtain ⟨y0, hsty0, y0_pc, htaily0, hregy0, hmemy0⟩ :=
    pst_call m0 55 _ _ rfl rfl hm0_pc (by decide) (by decide) _ 1282975 (rankTotal (c0 / 65056) (c1 / 86838) (c2 / 69178) (c3 / 65757)) (by decide) (by decide) hrank
      hm0_10 hm0_11 (pst_tail_of_eq hmemM0 htailw)
  have hy0_15 : y0.getReg .x15 = BitVec.ofNat 64 (c3 % 65757) := by
    rw [hregy0 .x15 (by decide), hregM0 .x15 (by decide), hregK .x15 (by decide), hv15]
  -- words 56..58: `a0 := 65757`, `a1 := a5`; word 59: `jal ra, muladd_u32`
  have hstM1 := symRun_reloc stSymM1 stIndepM1 (stCode 56 3 (by decide)) y0 y0_pc
    (by simp [Result.obligs, stSymM1.res, Oblig.all])
  set m1 := stSymM1.res.st.toState y0 (stSymM1.res.pc.eval y0 + ((SG_PC_pstub + BitVec.ofNat 64 (4 * 56)) - 0x1000#64)) with hm1
  have hm1_pc : m1.pc = SG_PC_pstub + BitVec.ofNat 64 (4 * 59) := by
    rw [hm1, SymState.toState_pc]; simp only [stSymM1.res, E.eval]; decide
  have hregM1 : RegsPreserved [.x10, .x11] y0 m1 := SymState.regsPreserved (by decide) y0 _
  have hmemM1 : ∀ a, m1.getMem a = y0.getMem a := SymState.memEq_of_nil stMemNilM1 y0 _
  have hm1_10 : m1.getReg .x10 = BitVec.ofNat 64 65757 := by
    rw [hm1, SymState.toState_getReg]; simp only [stSymM1.res, RegFile.get, E.eval, BinOp.eval]
  have hm1_11 : m1.getReg .x11 = BitVec.ofNat 64 (c3 % 65757) := by
    rw [hm1, SymState.toState_getReg]; simp only [stSymM1.res, RegFile.get, E.eval, BinOp.eval, hy0_15, BitVec.add_zero]
  obtain ⟨y1, hsty1, y1_pc, htaily1, hregy1, hmemy1⟩ :=
    pst_call m1 59 _ _ rfl rfl hm1_pc (by decide) (by decide) _ 65757 (c3 % 65757) (by decide) (by decide) (Nat.mod_lt _ (by decide))
      hm1_10 hm1_11 (pst_tail_of_eq hmemM1 htaily0)
  have hy1_14 : y1.getReg .x14 = BitVec.ofNat 64 (c2 % 69178) := by
    rw [hregy1 .x14 (by decide), hregM1 .x14 (by decide), hregy0 .x14 (by decide), hregM0 .x14 (by decide),
      hregK .x14 (by decide), hv14]
  -- words 60..62: `a0 := 69178`, `a1 := a4`; word 63: `jal ra, muladd_u32`
  have hstM2 := symRun_reloc stSymM2 stIndepM2 (stCode 60 3 (by decide)) y1 y1_pc
    (by simp [Result.obligs, stSymM2.res, Oblig.all])
  set m2 := stSymM2.res.st.toState y1 (stSymM2.res.pc.eval y1 + ((SG_PC_pstub + BitVec.ofNat 64 (4 * 60)) - 0x1000#64)) with hm2
  have hm2_pc : m2.pc = SG_PC_pstub + BitVec.ofNat 64 (4 * 63) := by
    rw [hm2, SymState.toState_pc]; simp only [stSymM2.res, E.eval]; decide
  have hregM2 : RegsPreserved [.x10, .x11] y1 m2 := SymState.regsPreserved (by decide) y1 _
  have hmemM2 : ∀ a, m2.getMem a = y1.getMem a := SymState.memEq_of_nil stMemNilM2 y1 _
  have hm2_10 : m2.getReg .x10 = BitVec.ofNat 64 69178 := by
    rw [hm2, SymState.toState_getReg]; simp only [stSymM2.res, RegFile.get, E.eval, BinOp.eval]
  have hm2_11 : m2.getReg .x11 = BitVec.ofNat 64 (c2 % 69178) := by
    rw [hm2, SymState.toState_getReg]; simp only [stSymM2.res, RegFile.get, E.eval, BinOp.eval, hy1_14, BitVec.add_zero]
  obtain ⟨y2, hsty2, y2_pc, htaily2, hregy2, hmemy2⟩ :=
    pst_call m2 63 _ _ rfl rfl hm2_pc (by decide) (by decide) _ 69178 (c2 % 69178) (by decide) (by decide) (Nat.mod_lt _ (by decide))
      hm2_10 hm2_11 (pst_tail_of_eq hmemM2 htaily1)
  have hy2_13 : y2.getReg .x13 = BitVec.ofNat 64 (c1 % 86838) := by
    rw [hregy2 .x13 (by decide), hregM2 .x13 (by decide), hregy1 .x13 (by decide), hregM1 .x13 (by decide),
      hregy0 .x13 (by decide), hregM0 .x13 (by decide), hregK .x13 (by decide), hv13]
  -- words 64..66: `a0 := 86838`, `a1 := a3`; word 67: `jal ra, muladd_u32`
  have hstM3 := symRun_reloc stSymM3 stIndepM3 (stCode 64 3 (by decide)) y2 y2_pc
    (by simp [Result.obligs, stSymM3.res, Oblig.all])
  set m3 := stSymM3.res.st.toState y2 (stSymM3.res.pc.eval y2 + ((SG_PC_pstub + BitVec.ofNat 64 (4 * 64)) - 0x1000#64)) with hm3
  have hm3_pc : m3.pc = SG_PC_pstub + BitVec.ofNat 64 (4 * 67) := by
    rw [hm3, SymState.toState_pc]; simp only [stSymM3.res, E.eval]; decide
  have hregM3 : RegsPreserved [.x10, .x11] y2 m3 := SymState.regsPreserved (by decide) y2 _
  have hmemM3 : ∀ a, m3.getMem a = y2.getMem a := SymState.memEq_of_nil stMemNilM3 y2 _
  have hm3_10 : m3.getReg .x10 = BitVec.ofNat 64 86838 := by
    rw [hm3, SymState.toState_getReg]; simp only [stSymM3.res, RegFile.get, E.eval, BinOp.eval]
  have hm3_11 : m3.getReg .x11 = BitVec.ofNat 64 (c1 % 86838) := by
    rw [hm3, SymState.toState_getReg]; simp only [stSymM3.res, RegFile.get, E.eval, BinOp.eval, hy2_13, BitVec.add_zero]
  obtain ⟨y3, hsty3, y3_pc, htaily3, hregy3, hmemy3⟩ :=
    pst_call m3 67 _ _ rfl rfl hm3_pc (by decide) (by decide) _ 86838 (c1 % 86838) (by decide) (by decide) (Nat.mod_lt _ (by decide))
      hm3_10 hm3_11 (pst_tail_of_eq hmemM3 htaily2)
  have hy3_12 : y3.getReg .x12 = BitVec.ofNat 64 (c0 % 65056) := by
    rw [hregy3 .x12 (by decide), hregM3 .x12 (by decide), hregy2 .x12 (by decide), hregM2 .x12 (by decide),
      hregy1 .x12 (by decide), hregM1 .x12 (by decide), hregy0 .x12 (by decide), hregM0 .x12 (by decide),
      hregK .x12 (by decide), hv12]
  -- words 68..70: `a0 := 65056`, `a1 := a2`; word 71: `jal ra, muladd_u32`
  have hstM4 := symRun_reloc stSymM4 stIndepM4 (stCode 68 3 (by decide)) y3 y3_pc
    (by simp [Result.obligs, stSymM4.res, Oblig.all])
  set m4 := stSymM4.res.st.toState y3 (stSymM4.res.pc.eval y3 + ((SG_PC_pstub + BitVec.ofNat 64 (4 * 68)) - 0x1000#64)) with hm4
  have hm4_pc : m4.pc = SG_PC_pstub + BitVec.ofNat 64 (4 * 71) := by
    rw [hm4, SymState.toState_pc]; simp only [stSymM4.res, E.eval]; decide
  have hregM4 : RegsPreserved [.x10, .x11] y3 m4 := SymState.regsPreserved (by decide) y3 _
  have hmemM4 : ∀ a, m4.getMem a = y3.getMem a := SymState.memEq_of_nil stMemNilM4 y3 _
  have hm4_10 : m4.getReg .x10 = BitVec.ofNat 64 65056 := by
    rw [hm4, SymState.toState_getReg]; simp only [stSymM4.res, RegFile.get, E.eval, BinOp.eval]
  have hm4_11 : m4.getReg .x11 = BitVec.ofNat 64 (c0 % 65056) := by
    rw [hm4, SymState.toState_getReg]; simp only [stSymM4.res, RegFile.get, E.eval, BinOp.eval, hy3_12, BitVec.add_zero]
  obtain ⟨y4, hsty4, y4_pc, htaily4, hregy4, hmemy4⟩ :=
    pst_call m4 71 _ _ rfl rfl hm4_pc (by decide) (by decide) _ 65056 (c0 % 65056) (by decide) (by decide) (Nat.mod_lt _ (by decide))
      hm4_10 hm4_11 (pst_tail_of_eq hmemM4 htaily3)
  -- word 72: `a1 := 0`
  have hstF := symRun_reloc stSymF stIndepF (stCode 72 1 (by decide)) y4 y4_pc
    (by simp [Result.obligs, stSymF.res, Oblig.all])
  set f := stSymF.res.st.toState y4 (stSymF.res.pc.eval y4 + ((SG_PC_pstub + BitVec.ofNat 64 (4 * 72)) - 0x1000#64)) with hf
  have hf_pc : f.pc = SG_PC_pstub + BitVec.ofNat 64 (4 * 73) := by
    rw [hf, SymState.toState_pc]; simp only [stSymF.res, E.eval]; decide
  have hregF : RegsPreserved [.x11] y4 f := SymState.regsPreserved (by decide) y4 _
  have hmemF : ∀ a, f.getMem a = y4.getMem a := SymState.memEq_of_nil stMemNilF y4 _
  have hf11 : f.getReg .x11 = 0#64 := by
    rw [hf, SymState.toState_getReg]; simp only [stSymF.res, RegFile.get, E.eval]
  -- word 73: `jalr zero, 0(s5)`
  have hfetch : fetch signImage f = some (.base (.JALR .x0 .x21 0#12)) := by
    rw [CodeAt.fetch_at codeAt_SG_pstub 73 0x000a8067#32 rfl f hf_pc]; rfl
  have hstR := Steps.of_jalr0 hfetch
  have hClob : RegsPreserved pstubClob u f := by
    have h1 := pst_regs_trans (L := pstubClob) hregH hregK (by decide) (by decide)
    have h2 := pst_regs_trans (L := pstubClob) h1 hregM0 (fun _ _ => by simp_all [pstubClob]) (by decide)
    have h3 := pst_regs_trans (L := pstubClob) h2 hregy0 (fun _ _ => by simp_all [pstubClob]) (by decide)
    have h4 := pst_regs_trans (L := pstubClob) h3 hregM1 (fun _ _ => by simp_all [pstubClob]) (by decide)
    have h5 := pst_regs_trans (L := pstubClob) h4 hregy1 (fun _ _ => by simp_all [pstubClob]) (by decide)
    have h6 := pst_regs_trans (L := pstubClob) h5 hregM2 (fun _ _ => by simp_all [pstubClob]) (by decide)
    have h7 := pst_regs_trans (L := pstubClob) h6 hregy2 (fun _ _ => by simp_all [pstubClob]) (by decide)
    have h8 := pst_regs_trans (L := pstubClob) h7 hregM3 (fun _ _ => by simp_all [pstubClob]) (by decide)
    have h9 := pst_regs_trans (L := pstubClob) h8 hregy3 (fun _ _ => by simp_all [pstubClob]) (by decide)
    have h10 := pst_regs_trans (L := pstubClob) h9 hregM4 (fun _ _ => by simp_all [pstubClob]) (by decide)
    have h11 := pst_regs_trans (L := pstubClob) h10 hregy4 (fun _ _ => by simp_all [pstubClob]) (by decide)
    exact pst_regs_trans (L := pstubClob) h11 hregF (fun _ _ => by simp_all [pstubClob]) (by decide)
  refine ⟨_, _, f.setPC (f.getReg .x21 &&& ~~~1#64),
    ((((((((((((hstH.trans hstK).trans hstM0).trans hsty0).trans hstM1).trans hsty1).trans hstM2).trans
      hsty2).trans hstM3).trans hsty3).trans hstM4).trans hsty4).trans hstF).trans hstR, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [stSymM0.res, stSymM1.res, stSymM2.res, stSymM3.res, stSymM4.res, stSymF.res]; omega
  · simp only [stSymM0.res, stSymM1.res, stSymM2.res, stSymM3.res, stSymM4.res, stSymF.res]; omega
  · change f.getReg .x21 &&& ~~~1#64 = _
    rw [hregF .x21 (by decide), hregy4 .x21 (by decide), hregM4 .x21 (by decide), hregy3 .x21 (by decide),
      hregM3 .x21 (by decide), hregy2 .x21 (by decide), hregM2 .x21 (by decide), hregy1 .x21 (by decide),
      hregM1 .x21 (by decide), hregy0 .x21 (by decide), hregM0 .x21 (by decide), hregK .x21 (by decide), hv21]
  · intro k
    rw [MachineState.getMem_setPC, hmemF, ← pst_horner c0 c1 c2 c3 N]
    exact htaily4 k
  · rw [MachineState.getReg_setPC]; exact hf11
  · intro r hr; rw [MachineState.getReg_setPC]; exact hClob r hr
  · refine pst_memo_trans (pst_memo_trans (pst_memo_trans (pst_memo_trans (pst_memo_trans (pst_memo_trans
      (pst_memo_trans (pst_memo_trans (pst_memo_trans (pst_memo_trans (pst_memo_trans (pst_memo_trans
      (pst_memo_of_eq hmemH) (pst_memo_of_eq hmemK)) (pst_memo_of_eq hmemM0)) hmemy0) (pst_memo_of_eq hmemM1))
      hmemy1) (pst_memo_of_eq hmemM2)) hmemy2) (pst_memo_of_eq hmemM3)) hmemy3) (pst_memo_of_eq hmemM4)) hmemy4)
      (pst_memo_of_eq ?_)
    intro a; rw [MachineState.getMem_setPC, hmemF]

end ShrincsGolfCandidate.F5_2871.Machine.SigCodec
