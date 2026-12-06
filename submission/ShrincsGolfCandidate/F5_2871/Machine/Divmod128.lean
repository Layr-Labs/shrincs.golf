import ShrincsGolfCandidate.F5_2871.Machine.Base

namespace ShrincsGolfCandidate.F5_2871.Machine.Divmod128

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.Base

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-- `divmod128_64` (15 words): `a0 = hi, a1 = lo, a2 = d` -> `a0 = (hi·2^64+lo)/d, a1 = (hi·2^64+lo)%d`. -/
def CODE_divmod128_64 : List (BitVec 32) := [
    0x00000293#32, 0x04000313#32, 0x03f5d393#32, 0x00159593#32, 0x00151513#32, 0x00756533#32, 0x00129293#32, 0x00c56663#32,
    0x40c50533#32, 0x00128293#32, 0xfff30313#32, 0xfc031ee3#32, 0x00050593#32, 0x00028513#32, 0x00008067#32]

/-- Registers clobbered by `divmod128_64` (preserves everything else, including `a2..a7`, `t3..t6`, `ra`, `sp`). -/
def divmod128_64Clob : List Reg := [.x5, .x6, .x7, .x10, .x11]

private def dmBlkInit : List (BitVec 32) := (CODE_divmod128_64.drop 0).take 2
private def dmBlkStep : List (BitVec 32) := (CODE_divmod128_64.drop 2).take 6
private def dmBlkSub  : List (BitVec 32) := (CODE_divmod128_64.drop 8).take 2
private def dmBlkLoop : List (BitVec 32) := (CODE_divmod128_64.drop 10).take 2
private def dmBlkEnd  : List (BitVec 32) := (CODE_divmod128_64.drop 12).take 2

shrincs_block dmSymInit := symRun {} dmBlkInit 0x1000#64 6
shrincs_block dmSymStep := symRun {} dmBlkStep 0x1000#64 10
shrincs_block dmSymSub  := symRun {} dmBlkSub  0x1000#64 6
shrincs_block dmSymLoop := symRun {} dmBlkLoop 0x1000#64 6
shrincs_block dmSymEnd  := symRun {} dmBlkEnd  0x1000#64 6

private theorem dmIndepInit : allPcIndep dmBlkInit = true := rfl
private theorem dmIndepStep : allPcIndep dmBlkStep = true := rfl
private theorem dmIndepSub  : allPcIndep dmBlkSub  = true := rfl
private theorem dmIndepLoop : allPcIndep dmBlkLoop = true := rfl
private theorem dmIndepEnd  : allPcIndep dmBlkEnd  = true := rfl

private theorem dmPresInit : regFilePreserved [.x5, .x6] dmSymInit.res.st.regs = true := rfl
private theorem dmPresStep : regFilePreserved [.x5, .x7, .x10, .x11] dmSymStep.res.st.regs = true := rfl
private theorem dmPresSub  : regFilePreserved [.x5, .x10] dmSymSub.res.st.regs = true := rfl
private theorem dmPresLoop : regFilePreserved [.x6] dmSymLoop.res.st.regs = true := rfl
private theorem dmPresEnd  : regFilePreserved [.x10, .x11] dmSymEnd.res.st.regs = true := rfl

private theorem dmMemNilInit : dmSymInit.res.st.mem = [] := rfl
private theorem dmMemNilStep : dmSymStep.res.st.mem = [] := rfl
private theorem dmMemNilSub  : dmSymSub.res.st.mem  = [] := rfl
private theorem dmMemNilLoop : dmSymLoop.res.st.mem = [] := rfl
private theorem dmMemNilEnd  : dmSymEnd.res.st.mem  = [] := rfl

private theorem bv_ult_eq (a b : Word) : BitVec.ult a b = decide (a.toNat < b.toNat) := by
  simp [BitVec.ult]

private theorem bv0_toNat : (0#64 : Word).toNat = 0 := by
  rw [BitVec.toNat_ofNat, Nat.zero_mod]

private theorem bv_ofNat_sub_nat {a b : Nat} (h : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have h1 : BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b = BitVec.ofNat 64 a := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel h]
  rw [← h1]; simp

private theorem bv_shl1_or_bit {r b : Nat} (_hr : r < 2 ^ 63) (hb : b < 2) :
    (BitVec.ofNat 64 r <<< ((1#64 : Word).toNat % 64)) ||| BitVec.ofNat 64 b =
      BitVec.ofNat 64 (2 * r + b) := by
  have h1m : (1#64 : Word).toNat % 64 = 1 := by decide
  rw [h1m]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  cases i with
  | zero =>
    simp only [Nat.not_lt_zero, Nat.lt_irrefl, Nat.zero_lt_one, decide_true, Bool.not_true,
      Bool.false_and, Bool.false_or, Nat.testBit_zero]
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> simp [Nat.mul_mod_right]
  | succ i' =>
    have hb0 : b.testBit (i' + 1) = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ (Nat.zero_le i'))))
    simp only [hb0, Bool.or_false, show ¬ (i' + 1 < 1) by omega, decide_false, Bool.not_false,
      Bool.true_and, Nat.add_sub_cancel]
    have hdiv : (2 * r + b) / 2 = r := by omega
    rw [Nat.testBit_succ, hdiv]
    simp [hi, show i' < 64 by omega]

private theorem bv_shl1_ofNat (x : Nat) :
    BitVec.ofNat 64 x <<< ((1#64 : Word).toNat % 64) = BitVec.ofNat 64 (2 * x) := by
  have h1m : (1#64 : Word).toNat % 64 = 1 := by decide
  rw [h1m]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.pow_one]
  rw [Nat.mul_comm (x % 2 ^ 64) 2, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem dm128_loop_spec {image : Image} {base : Word}
    (hsubStep : CodeAt image (base + BitVec.ofNat 64 (4 * 2)) dmBlkStep)
    (hsubSub  : CodeAt image (base + BitVec.ofNat 64 (4 * 8)) dmBlkSub)
    (hsubLoop : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) dmBlkLoop)
    (hi lo d : Nat) (hhi : hi < d) (hd : d < 2 ^ 63) (_hlo : lo < 2 ^ 64) :
    ∀ rem (s : MachineState),
      0 < rem → rem ≤ 64 →
      let k := 64 - rem
      let X := hi * 2 ^ 64 + lo
      s.pc = base + BitVec.ofNat 64 (4 * 2) →
      s.getReg .x10 = BitVec.ofNat 64 ((X / 2 ^ rem) % d) →
      s.getReg .x11 = BitVec.ofNat 64 ((lo % 2 ^ rem) * 2 ^ k) →
      s.getReg .x12 = BitVec.ofNat 64 d →
      s.getReg .x5 = BitVec.ofNat 64 ((X / 2 ^ rem) / d) →
      s.getReg .x6 = BitVec.ofNat 64 rem →
      ∃ st cy t, st ≤ 10 * rem ∧ cy ≤ 10 * rem ∧
        Steps image s st cy t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 12) ∧
        t.getReg .x10 = BitVec.ofNat 64 (X % d) ∧
        t.getReg .x5 = BitVec.ofNat 64 (X / d) ∧
        RegsPreserved divmod128_64Clob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro rem
  induction rem with
  | zero => intro _ h0; omega
  | succ rem ih =>
    intro s _ hrem k X hpc hx10 hx11 hx12 hx5 hx6
    have hd_pos : 0 < d := by omega
    have hX_split : X / 2 ^ rem = 2 * (X / 2 ^ (rem + 1)) + (lo % 2 ^ (rem + 1)) / 2 ^ rem := by
      have h1 : X / 2 ^ (rem + 1) = (X / 2 ^ rem) / 2 := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
      have h2 : (X / 2 ^ rem) % 2 = (lo % 2 ^ (rem + 1)) / 2 ^ rem := by
        have hpow : 2 ^ 64 = 2 ^ (rem + 1) * 2 ^ (64 - (rem + 1)) := by
          rw [← pow_add]; congr 1; omega
        have hXmod : X % 2 ^ (rem + 1) = lo % 2 ^ (rem + 1) := by
          change (hi * 2 ^ 64 + lo) % 2 ^ (rem + 1) = lo % 2 ^ (rem + 1)
          rw [hpow, show hi * (2 ^ (rem + 1) * 2 ^ (64 - (rem + 1))) =
            (hi * 2 ^ (64 - (rem + 1))) * 2 ^ (rem + 1) by ring,
            Nat.add_comm, Nat.add_mul_mod_self_right]
        have h3 : (X / 2 ^ rem) % 2 = (X % 2 ^ (rem + 1)) / 2 ^ rem := by
          have hd1 := Nat.div_add_mod X (2 ^ (rem + 1))
          have h2p : 2 ^ (rem + 1) = 2 ^ rem * 2 := pow_succ 2 rem
          have hstep : X / 2 ^ rem = 2 * (X / (2 ^ rem * 2)) + X % (2 ^ rem * 2) / 2 ^ rem := by
            conv_lhs => rw [← hd1, h2p]
            rw [show 2 ^ rem * 2 * (X / (2 ^ rem * 2)) = (2 * (X / (2 ^ rem * 2))) * 2 ^ rem by ring,
              Nat.add_comm, Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 2) rem), Nat.add_comm]
          rw [hstep, Nat.mul_add_mod_self_left, h2p]
          have hlt2 : X % (2 ^ rem * 2) / 2 ^ rem < 2 := by
            rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide : 0 < 2) rem), Nat.mul_comm]
            exact Nat.mod_lt X (by positivity)
          exact Nat.mod_eq_of_lt hlt2
        rw [h3, hXmod]
      rw [h1, ← h2]; exact (Nat.div_add_mod (X / 2 ^ rem) 2).symm
    set bit := (lo % 2 ^ (rem + 1)) / 2 ^ rem
    have hbit_lt : bit < 2 := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide : 0 < 2) rem), Nat.mul_comm, ← pow_succ]
      exact Nat.mod_lt lo (pow_pos (by decide : 0 < 2) (rem + 1))
    have hshift_lt : (lo % 2 ^ (rem + 1)) * 2 ^ k < 2 ^ 64 := by
      have h1 : lo % 2 ^ (rem + 1) < 2 ^ (rem + 1) := Nat.mod_lt lo (pow_pos (by decide : 0 < 2) (rem + 1))
      have h2 : 2 ^ (rem + 1) * 2 ^ k = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (pow_pos (by decide : 0 < 2) k)) (le_of_eq h2)
    have hmsb : BitVec.ofNat 64 ((lo % 2 ^ (rem + 1)) * 2 ^ k) >>> ((63#64 : Word).toNat % 64) =
        BitVec.ofNat 64 bit := by
      have h63 : (63#64 : Word).toNat % 64 = 63 := by decide
      rw [h63]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hshift_lt, bv_ofNat_toNat_of_lt (by omega),
        Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ 63 = 2 ^ rem * 2 ^ k := by rw [← pow_add]; congr 1; omega
      rw [hpow, Nat.mul_div_mul_right _ _ (pow_pos (by decide : 0 < 2) k)]
    have ha1_next : BitVec.ofNat 64 ((lo % 2 ^ (rem + 1)) * 2 ^ k) <<< ((1#64 : Word).toNat % 64) =
        BitVec.ofNat 64 ((lo % 2 ^ rem) * 2 ^ (64 - rem)) := by
      rw [bv_shl1_ofNat]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have h1 : lo % 2 ^ (rem + 1) = bit * 2 ^ rem + lo % 2 ^ rem := by
        have hdm := Nat.div_add_mod (lo % 2 ^ (rem + 1)) (2 ^ rem)
        have hmod : lo % 2 ^ (rem + 1) % 2 ^ rem = lo % 2 ^ rem :=
          Nat.mod_mod_of_dvd lo (Nat.pow_dvd_pow 2 (Nat.le_succ rem))
        rw [hmod, Nat.mul_comm (2 ^ rem)] at hdm; exact hdm.symm
      have h2 : 2 ^ rem * (2 * 2 ^ k) = 2 ^ 64 := by
        rw [show 2 ^ rem * (2 * 2 ^ k) = (2 ^ rem * 2) * 2 ^ k by ring, ← pow_succ, ← pow_add]; congr 1; omega
      have h3 : 2 * ((lo % 2 ^ (rem + 1)) * 2 ^ k) =
          (lo % 2 ^ rem) * 2 ^ (64 - rem) + bit * 2 ^ 64 := by
        rw [h1, show 2 ^ (64 - rem) = 2 * 2 ^ k by rw [show 64 - rem = k + 1 by omega, pow_succ, Nat.mul_comm]]
        calc 2 * ((bit * 2 ^ rem + lo % 2 ^ rem) * 2 ^ k)
            = lo % 2 ^ rem * (2 * 2 ^ k) + bit * (2 ^ rem * (2 * 2 ^ k)) := by ring
          _ = lo % 2 ^ rem * (2 * 2 ^ k) + bit * 2 ^ 64 := by rw [h2]
      rw [h3, Nat.add_mul_mod_self_right]
    set qOld := (X / 2 ^ (rem + 1)) / d
    set rOld := (X / 2 ^ (rem + 1)) % d
    set rCand := 2 * rOld + bit
    have hrOld_lt : rOld < d := Nat.mod_lt _ hd_pos
    have hrCand_lt : rCand < 2 * d := by omega
    have hdiv_step : X / 2 ^ rem = (2 * qOld) * d + rCand := by
      have hdm := Nat.div_add_mod (X / 2 ^ (rem + 1)) d
      rw [hX_split]; change 2 * (X / 2 ^ (rem + 1)) + bit = (2 * qOld) * d + (2 * rOld + bit)
      have : X / 2 ^ (rem + 1) = d * qOld + rOld := hdm.symm
      rw [this]; ring
    -- Step + optional Sub -> opaque s2 at pc = base + 4*10
    obtain ⟨st1, cy1, s2, hst1_le, hcy1_le, hst1, hs2_pc, hs2_a0, hs2_a1, hs2_t0, hreg1, hmem1⟩ :
        ∃ st1 cy1 s2, st1 ≤ 8 ∧ cy1 ≤ 8 ∧ Steps image s st1 cy1 s2 ∧
          s2.pc = base + BitVec.ofNat 64 (4 * 10) ∧
          s2.getReg .x10 = BitVec.ofNat 64 ((X / 2 ^ rem) % d) ∧
          s2.getReg .x11 = BitVec.ofNat 64 ((lo % 2 ^ rem) * 2 ^ (64 - rem)) ∧
          s2.getReg .x5 = BitVec.ofNat 64 ((X / 2 ^ rem) / d) ∧
          RegsPreserved [.x5, .x7, .x10, .x11] s s2 ∧ (∀ a, s2.getMem a = s.getMem a) := by
      have hstS := symRun_reloc dmSymStep dmIndepStep hsubStep s hpc trivial
      set s1 := dmSymStep.res.st.toState s
        (dmSymStep.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 2) - 0x1000#64))
      have hs1_reg : RegsPreserved [.x5, .x7, .x10, .x11] s s1 := SymState.regsPreserved dmPresStep s _
      have hs1_mem : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dmMemNilStep s _
      have hs1_a0 : s1.getReg .x10 = BitVec.ofNat 64 rCand := by
        simp only [s1, SymState.toState_getReg, dmSymStep.res, RegFile.get, E.eval, BinOp.eval,
          hx10, hx11, hmsb]
        exact bv_shl1_or_bit (by omega) hbit_lt
      have hs1_a1 : s1.getReg .x11 = BitVec.ofNat 64 ((lo % 2 ^ rem) * 2 ^ (64 - rem)) := by
        simp only [s1, SymState.toState_getReg, dmSymStep.res, RegFile.get, E.eval, BinOp.eval, hx11]
        exact ha1_next
      have hs1_t0 : s1.getReg .x5 = BitVec.ofNat 64 (2 * qOld) := by
        simp only [s1, SymState.toState_getReg, dmSymStep.res, RegFile.get, E.eval, BinOp.eval, hx5]
        exact bv_shl1_ofNat qOld
      have ha0_expr : (s.getReg .x10 <<< ((1#64 : Word).toNat % 64)) |||
          (s.getReg .x11 >>> ((63#64 : Word).toNat % 64)) = BitVec.ofNat 64 rCand := by
        simpa [s1, SymState.toState_getReg, dmSymStep.res, RegFile.get, E.eval, BinOp.eval] using hs1_a0
      have hult_iff : BitVec.ult (BitVec.ofNat 64 rCand) (BitVec.ofNat 64 d) = decide (rCand < d) := by
        rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      by_cases hlt : rCand < d
      · have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 10) := by
          simp only [s1, SymState.toState_pc, dmSymStep.res, E.eval, BinOp.eval, CmpOp.eval,
            ha0_expr, hx12, hult_iff, hlt, decide_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 2)) 32#64
        have hq_eq : (X / 2 ^ rem) / d = 2 * qOld := by
          rw [hdiv_step, Nat.mul_comm (2 * qOld) d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hlt, Nat.add_zero]
        have hr_eq : (X / 2 ^ rem) % d = rCand := by
          rw [hdiv_step, Nat.mul_comm (2 * qOld) d, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        exact ⟨6, 6, s1, by omega, by omega, Steps.of_eq hstS rfl rfl, hs1_pc,
          by rw [hr_eq]; exact hs1_a0, hs1_a1, by rw [hq_eq]; exact hs1_t0, hs1_reg, hs1_mem⟩
      · have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 8) := by
          simp only [s1, SymState.toState_pc, dmSymStep.res, E.eval, BinOp.eval, CmpOp.eval,
            ha0_expr, hx12, hult_iff, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 2)) 24#64
        have hstSub := symRun_reloc dmSymSub dmIndepSub hsubSub s1 hs1_pc trivial
        set s2 := dmSymSub.res.st.toState s1
          (dmSymSub.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 8) - 0x1000#64))
        have hs2_reg' : RegsPreserved [.x5, .x10] s1 s2 := SymState.regsPreserved dmPresSub s1 _
        have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 10) := by
          simp only [s2, SymState.toState_pc, dmSymSub.res, E.eval, BinOp.eval, CmpOp.eval]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 8)) 8#64
        have hq_eq : (X / 2 ^ rem) / d = 2 * qOld + 1 := by
          have h1 : X / 2 ^ rem = d * (2 * qOld + 1) + (rCand - d) := by
            rw [hdiv_step, Nat.mul_comm (2 * qOld) d, Nat.mul_add, Nat.mul_one]; omega
          rw [h1, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hr_eq : (X / 2 ^ rem) % d = rCand - d := by
          have h1 : X / 2 ^ rem = d * (2 * qOld + 1) + (rCand - d) := by
            rw [hdiv_step, Nat.mul_comm (2 * qOld) d, Nat.mul_add, Nat.mul_one]; omega
          rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        refine ⟨8, 8, s2, le_rfl, le_rfl, Steps.of_eq (hstS.trans hstSub) rfl rfl, hs2_pc, ?_,
          (hs2_reg' .x11 (by decide)).trans hs1_a1, ?_,
          hs1_reg.trans hs2_reg' (fun _ h => h) (by decide),
          fun a => (SymState.memEq_of_nil dmMemNilSub s1 _ a).trans (hs1_mem a)⟩
        · simp only [s2, SymState.toState_getReg, dmSymSub.res, RegFile.get, E.eval, BinOp.eval,
            hs1_a0, (hs1_reg .x12 (by decide)).trans hx12, hr_eq]
          exact bv_ofNat_sub_nat (by omega)
        · simp only [s2, SymState.toState_getReg, dmSymSub.res, RegFile.get, E.eval, BinOp.eval,
            hs1_t0, hq_eq, ← BitVec.ofNat_add]
    -- Loop check (words 10..11) -> s3
    have hs2_x6 : s2.getReg .x6 = BitVec.ofNat 64 (rem + 1) := (hreg1 .x6 (by decide)).trans hx6
    have hstL := symRun_reloc dmSymLoop dmIndepLoop hsubLoop s2 hs2_pc trivial
    set s3 := dmSymLoop.res.st.toState s2
      (dmSymLoop.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 10) - 0x1000#64))
    have hs3_reg' : RegsPreserved [.x6] s2 s3 := SymState.regsPreserved dmPresLoop s2 _
    have hs3_reg : RegsPreserved divmod128_64Clob s s3 := hreg1.trans hs3_reg' (by decide) (by decide)
    have hs3_mem : ∀ a, s3.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil dmMemNilLoop s2 _ a).trans (hmem1 a)
    have hs3_x6 : s3.getReg .x6 = BitVec.ofNat 64 rem := by
      simp only [s3, SymState.toState_getReg, dmSymLoop.res, RegFile.get, E.eval, BinOp.eval, hs2_x6]
      rw [show (0xffffffffffffffff#64 : Word) = -1#64 by decide, ← BitVec.sub_eq_add_neg,
        bv_ofNat_sub_nat (by omega), Nat.add_sub_cancel]
    have hx6_add : s2.getReg .x6 + 0xffffffffffffffff#64 = BitVec.ofNat 64 rem := by
      simpa [s3, SymState.toState_getReg, dmSymLoop.res, RegFile.get, E.eval, BinOp.eval] using hs3_x6
    cases rem with
    | zero =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 12) := by
        simp only [s3, SymState.toState_pc, dmSymLoop.res, E.eval, BinOp.eval, CmpOp.eval,
          hx6_add, bne_self_eq_false, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 10)) 8#64
      exact ⟨st1 + 2, cy1 + 2, s3, by omega, by omega, Steps.of_eq (hst1.trans hstL) rfl rfl,
        hs3_pc, by simpa using (hs3_reg' .x10 (by decide)).trans hs2_a0,
        by simpa using (hs3_reg' .x5 (by decide)).trans hs2_t0, hs3_reg, hs3_mem⟩
    | succ rem' =>
      have hne0 : (BitVec.ofNat 64 (rem' + 1) != 0#64) = true := by
        rw [bne_iff_ne]; intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), bv0_toNat] at this; omega
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 2) := by
        simp only [s3, SymState.toState_pc, dmSymLoop.res, E.eval, BinOp.eval, CmpOp.eval,
          hx6_add, hne0, ↓reduceIte]
        have h1 : (0x0fe0#64 : Word) = 0x1000#64 + (-32#64) := by decide
        rw [h1]; exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 10)) (-32#64)
      obtain ⟨st2, cy2, t, hst2_le, hcy2_le, hst2, htpc, hta0, htt0, htreg, htmem⟩ :=
        ih s3 (by omega) (by omega) hs3_pc ((hs3_reg' .x10 (by decide)).trans hs2_a0)
          ((hs3_reg' .x11 (by decide)).trans hs2_a1) ((hs3_reg .x12 (by decide)).trans hx12)
          ((hs3_reg' .x5 (by decide)).trans hs2_t0) hs3_x6
      exact ⟨st1 + 2 + st2, cy1 + 2 + cy2, t, by omega, by omega,
        (Steps.of_eq (hst1.trans hstL) rfl rfl).trans hst2, htpc, hta0, htt0,
        hs3_reg.trans htreg (fun _ h => h) (fun _ h => h), fun a => (htmem a).trans (hs3_mem a)⟩

theorem divmod128_64_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_divmod128_64)
    (hi lo d : Nat) (hhi : hi < d) (hd : d < 2 ^ 63) (hlo : lo < 2 ^ 64)
    (s : MachineState) (hpc : s.pc = base)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 hi)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 lo)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 d) :
    ∃ k c t, k ≤ 645 ∧ c ≤ 645 ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 ((hi * 2 ^ 64 + lo) / d) ∧
      t.getReg .x11 = BitVec.ofNat 64 ((hi * 2 ^ 64 + lo) % d) ∧
      RegsPreserved divmod128_64Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsubInit : CodeAt image base dmBlkInit := by simpa [dmBlkInit] using CodeAt.sub hcode 0 2 (by decide)
  have hsubStep : CodeAt image (base + BitVec.ofNat 64 (4 * 2)) dmBlkStep := CodeAt.sub hcode 2 6 (by decide)
  have hsubSub  : CodeAt image (base + BitVec.ofNat 64 (4 * 8)) dmBlkSub  := CodeAt.sub hcode 8 2 (by decide)
  have hsubLoop : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) dmBlkLoop := CodeAt.sub hcode 10 2 (by decide)
  have hsubEnd  : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) dmBlkEnd := CodeAt.sub hcode 12 2 (by decide)
  have hret     : CODE_divmod128_64[14]? = some 0x00008067#32 := by decide
  have hstInit := symRun_reloc dmSymInit dmIndepInit hsubInit s hpc trivial
  set s1 := dmSymInit.res.st.toState s (dmSymInit.res.pc.eval s + (base - 0x1000#64))
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 2) := by
    simp only [s1, SymState.toState_pc, dmSymInit.res, E.eval, BinOp.eval, CmpOp.eval]
    have := bv_reloc_pc base 0#64 8#64; simpa using this
  have hs1_reg : RegsPreserved [.x5, .x6] s s1 := SymState.regsPreserved dmPresInit s _
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dmMemNilInit s _
  have hX64 : (hi * 2 ^ 64 + lo) / 2 ^ 64 = hi := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 2) 64),
      Nat.div_eq_of_lt hlo, Nat.zero_add]
  obtain ⟨stL, cyL, s2, hstL_le, hcyL_le, hstL, hs2_pc, hs2_a0, hs2_t0, hregL, hmemL⟩ :=
    dm128_loop_spec hsubStep hsubSub hsubLoop hi lo d hhi hd hlo 64 s1 (by omega) le_rfl hs1_pc
      (by rw [(hs1_reg .x10 (by decide)).trans ha0, hX64, Nat.mod_eq_of_lt hhi])
      (by rw [(hs1_reg .x11 (by decide)).trans ha1, Nat.mod_eq_of_lt hlo]; simp)
      ((hs1_reg .x12 (by decide)).trans ha2)
      (by simp only [s1, SymState.toState_getReg, dmSymInit.res, RegFile.get, E.eval, hX64, Nat.div_eq_of_lt hhi])
      (by simp [s1, SymState.toState_getReg, dmSymInit.res, RegFile.get, E.eval])
  have hstEnd := symRun_reloc dmSymEnd dmIndepEnd hsubEnd s2 hs2_pc trivial
  set s3 := dmSymEnd.res.st.toState s2 (dmSymEnd.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 12) - 0x1000#64))
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 14) := by
    simp only [s3, SymState.toState_pc, dmSymEnd.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 12)) 8#64
  have hs3_reg' : RegsPreserved [.x10, .x11] s2 s3 := SymState.regsPreserved dmPresEnd s2 _
  have hreg_all : RegsPreserved divmod128_64Clob s s3 :=
    (hs1_reg.trans hregL (by decide) (fun _ h => h)).trans hs3_reg' (fun _ h => h) (by decide)
  have hmem_all : ∀ a, s3.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil dmMemNilEnd s2 _ a).trans ((hmemL a).trans (hs1_mem a))
  have hstRet := Steps.of_ret hcode 14 hret s3 hs3_pc
  set t := s3.setPC (s3.getReg .x1 &&& ~~~1#64)
  refine ⟨2 + stL + 2 + 1, 2 + cyL + 2 + 1, t, by omega, by omega,
    ((Steps.of_eq hstInit rfl rfl).trans hstL).trans (Steps.of_eq (hstEnd.trans hstRet) rfl rfl),
    by change s3.getReg .x1 &&& ~~~1#64 = _; rw [hreg_all .x1 (by decide)],
    ?_, ?_,
    fun r hr => by dsimp only [t]; rw [MachineState.getReg_setPC]; exact hreg_all r hr,
    fun a => by dsimp only [t]; rw [MachineState.getMem_setPC]; exact hmem_all a⟩
  · dsimp only [t]; rw [MachineState.getReg_setPC]
    simp only [s3, SymState.toState_getReg, dmSymEnd.res, RegFile.get, E.eval, BinOp.eval, hs2_t0, BitVec.add_zero]
  · dsimp only [t]; rw [MachineState.getReg_setPC]
    simp only [s3, SymState.toState_getReg, dmSymEnd.res, RegFile.get, E.eval, BinOp.eval, hs2_a0, BitVec.add_zero]

end ShrincsGolfCandidate.F5_2871.Machine.Divmod128
