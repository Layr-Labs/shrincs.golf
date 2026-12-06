import ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeLoad
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeStep

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeTerm

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeFrame
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeLoad (productBits)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeStep (termBits)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsFactorial
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsWords
open private append_nat from ShrincsGolfCandidate.F139_2846.Machine.SignWotsRankRun

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

private abbrev byteWord (n : Nat) : Word := (BitVec.ofNat 8 n).zeroExtend 64
private abbrev chooseWord (k j : Nat) : Word := (BitVec.ofNat 32 (Nat.choose k j)).zeroExtend 64

private theorem restore_shift (n b k : Nat) (hn : b + k ≤ n) (hv : n - b - k < 64) :
    let d := byteWord n - (byteWord b + byteWord k)
    d.toNat % 64 = n - b - k ∧ (~~~(d &&& 255#64)).toNat % 64 = 63 - (n - b - k) := by
  dsimp only
  let d := byteWord n - (byteWord b + byteWord k)
  have he : d.toNat % 64 = n - b - k := by
    simp only [d, byteWord, BitVec.toNat_sub, BitVec.toNat_add, BitVec.zeroExtend_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hh : (~~~(d &&& 255#64)).toNat % 64 = 63 - (n - b - k) := by
    simp only [BitVec.toNat_not, BitVec.toNat_and, BitVec.toNat_ofNat]
    change (2 ^ 64 - 1 - (d.toNat &&& 255)) % 64 = _
    rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  exact ⟨he, hh⟩

private def arithmeticCode := (sign_block_35f4.drop 23).take 16
shrincs_block arithmeticBlock := symRun {} arithmeticCode 0x3650#64 16

abbrev arithmeticClobbers := [Reg.x8, .x9, .x29, .x30, .x31]
abbrev readClobbers := [Reg.x29, .x30]

private theorem read_values (s : MachineState) (b k : Nat) (hb : b + k ≤ 526)
    (hpc : s.pc = 0x3648#64) (hValN : s.getReg .x29 + 1024#64 = valAddress (b + k))
    (hValB : s.getReg .x30 + 1024#64 = valAddress b) (hTables : TablesAt s) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = 0x3650#64 ∧
      t.getReg .x29 = byteWord (valuation (b + k)) ∧ t.getReg .x30 = byteWord (valuation b) ∧
      RegsPreserved readClobbers s t ∧ t.mem = s.mem := by
  have hNValid : accessValid (s.getReg .x29 + signExtend12 1024#12) 1 = true := by
    change accessValid (s.getReg .x29 + 1024#64) 1 = true
    rw [hValN]
    apply accessValid_of_nat <;> simp only [valAddress, BitVec.toNat_ofNat, MEMORY_BYTES] <;> omega
  have hFetch : fetch signImage s = some (.base (.LBU .x29 .x29 1024#12)) :=
    CodeAt.fetch_at codeAt_sign_block_35f4 21 _ rfl s hpc
  let u := ((s.setReg .x29 ((s.getByte (s.getReg .x29 + signExtend12 1024#12)).zeroExtend 64)).setPC (s.pc + 4#64))
  have hsu : Steps signImage s 1 1 u := Steps.of_lbu hFetch hNValid
  have huPc : u.pc = 0x364c#64 := by change s.pc + 4#64 = _; rw [hpc]; rfl
  have huB : u.getReg .x30 + signExtend12 1024#12 = valAddress b := hValB
  have huValid : accessValid (u.getReg .x30 + signExtend12 1024#12) 1 = true := by
    rw [huB]
    apply accessValid_of_nat <;> simp only [valAddress, BitVec.toNat_ofNat, MEMORY_BYTES] <;> omega
  have huFetch : fetch signImage u = some (.base (.LBU .x30 .x30 1024#12)) :=
    CodeAt.fetch_at codeAt_sign_block_35f4 22 _ rfl u huPc
  let t := ((u.setReg .x30 ((u.getByte (u.getReg .x30 + signExtend12 1024#12)).zeroExtend 64)).setPC (u.pc + 4#64))
  have hut : Steps signImage u 1 1 t := Steps.of_lbu huFetch huValid
  refine ⟨t, hsu.trans hut, ?_, ?_, ?_, ?_, rfl⟩
  · change u.pc + 4#64 = _
    rw [huPc]
    rfl
  · have hTU : t.getReg .x29 = u.getReg .x29 := by
      change (u.setReg .x30 ((u.getByte (u.getReg .x30 + signExtend12 1024#12)).zeroExtend 64)).getReg .x29 =
        u.getReg .x29
      exact MachineState.getReg_setReg_ne u .x30 .x29 _ (by decide)
    have hUS : u.getReg .x29 = (s.getByte (s.getReg .x29 + signExtend12 1024#12)).zeroExtend 64 := by
      change (s.setReg .x29 ((s.getByte (s.getReg .x29 + signExtend12 1024#12)).zeroExtend 64)).getReg .x29 = _
      exact MachineState.getReg_setReg_eq (by decide : Reg.x29 ≠ Reg.x0)
    rw [hTU, hUS, show signExtend12 1024#12 = 1024#64 from rfl, hValN, hTables.val _ hb]
  · change (u.setReg .x30 _).getReg .x30 = _
    rw [MachineState.getReg_setReg_eq (by decide), huB]
    exact congrArg (BitVec.zeroExtend 64) (hTables.val _ (by omega))
  · intro r hr
    change (u.setReg .x30 _).getReg r = _
    rw [MachineState.getReg_setReg_ne _ _ _ _ (by intro h; exact hr (by simp [h]))]
    change (s.setReg .x29 _).getReg r = _
    exact MachineState.getReg_setReg_ne _ _ _ _ (by intro h; exact hr (by simp [h]))

private theorem choose_fit (k j : Nat) (hk : k ≤ 22) (hj : j ≤ k) :
    chooseWord k j = BitVec.ofNat 64 (Nat.choose k j) := by
  have h : Nat.choose k j < 2 ^ 32 := by
    have := Nat.choose_le_two_pow k j
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    omega
  apply BitVec.eq_of_toNat_eq
  simp only [chooseWord, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- Apply the small binomial coefficient and restore the power of two.
    The parity test chooses the sign before the term enters the sum. -/
theorem compute (s : MachineState) (b k j : Nat) (hk : k ≤ 22) (hj : j ≤ k) (hb : b + k ≤ 526)
    (hpc : s.pc = 0x3650#64)
    (hN : s.getReg .x29 = byteWord (valuation (b + k)))
    (hB : s.getReg .x30 = byteWord (valuation b))
    (hK : s.getReg .x5 = byteWord (valuation k))
    (hJ : s.getReg .x15 = BitVec.ofNat 64 j)
    (hChoose : s.getReg .x18 = chooseWord k j)
    (hProd : productBits s = BitVec.ofNat 128 (oddFactorial (b + k)) * inverse b) :
    ∃ t, Steps signImage s 16 25 t ∧ t.pc = (if j % 2 = 0 then 0x36a0#64 else 0x3690#64) ∧
      termBits t = BitVec.ofNat 128 (oddFactorial (b + k)) * inverse b *
        BitVec.ofNat 128 (Nat.choose k j) * BitVec.ofNat 128 (2 ^ (valuation (b + k) - valuation b - valuation k)) ∧
      RegsPreserved arithmeticClobbers s t ∧ t.mem = s.mem := by
  let t := arithmeticBlock.res.toState s
  let delta := valuation (b + k) - valuation b - valuation k
  let d := s.getReg .x29 - (s.getReg .x5 + s.getReg .x30)
  have hVal := valuation_ge (b + k) k (by omega) hb
  have hShift := valuation_shift_lt (b + k) k hb hk
  rw [Nat.add_sub_cancel] at hVal hShift
  have hD : d.toNat % 64 = delta ∧ (~~~(d &&& 255#64)).toNat % 64 = 63 - delta := by
    dsimp only [d, delta]
    rw [hN, hB, hK, BitVec.add_comm]
    exact restore_shift _ _ _ hVal hShift
  let low := s.getReg .x9 * s.getReg .x18
  let hi := rv64_mulhu (s.getReg .x9) (s.getReg .x18) + (s.getReg .x31 + s.getReg .x8) * s.getReg .x18
  have hNot (z : Word) : z ^^^ 0xffffffffffffffff#64 = ~~~z := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hz : (0xffffffffffffffff#64 : Word).getLsbD i = true := by
      interval_cases i <;> decide
    rw [BitVec.getLsbD_xor, hz, BitVec.getLsbD_not]
    simp [hi]
  have hOut : termBits t = ((hi <<< delta) ||| ((low >>> 1) >>> (63 - delta))) ++ (low <<< delta) := by
    change (((hi <<< (d.toNat % 64)) ||| ((low >>> 1) >>> (((d &&& 255#64) ^^^ 0xffffffffffffffff#64).toNat % 64))) ++
      (low <<< (d.toNat % 64))) = (((hi <<< delta) ||| ((low >>> 1) >>> (63 - delta))) ++ (low <<< delta))
    rw [hNot, hD.1, hD.2]
  have hC : (0#64 ++ s.getReg .x18) = BitVec.ofNat 128 (Nat.choose k j) := by
    rw [hChoose, choose_fit k j hk hj]
    apply BitVec.eq_of_toNat_eq
    simp only [append_nat, BitVec.toNat_ofNat]
    have h : Nat.choose k j < 2 ^ 32 := by
      have := Nat.choose_le_two_pow k j
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
      omega
    omega
  have hMul : hi ++ low = productBits s * BitVec.ofNat 128 (Nat.choose k j) := by
    have hM := mul_limbs (s.getReg .x31 + s.getReg .x8) (s.getReg .x9) 0#64 (s.getReg .x18)
    rw [hC] at hM
    simpa [hi, low, productBits] using hM
  have hSh (x : BitVec 128) : x <<< delta = x * BitVec.ofNat 128 (2 ^ delta) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.mul_mod_mod]
  refine ⟨t, symRun_sound arithmeticBlock (CodeAt.sub codeAt_sign_block_35f4 23 16 (by decide)) s hpc
    (by simp [Result.obligs, arithmeticBlock.res, Oblig.all]), ?_, ?_,
    SymState.regsPreserved (st := arithmeticBlock.res.st) rfl s _, rfl⟩
  · change (if CmpOp.eval .eq (s.getReg .x15 &&& 1#64) 0#64 then _ else _) = _
    rw [hJ]
    simp only [E.eval]
    have hjmax : j ≤ 22 := hj.trans hk
    interval_cases j <;> decide
  · rw [hOut, shift_limbs hi low delta hShift, hSh, hMul, hProd]

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeTerm
