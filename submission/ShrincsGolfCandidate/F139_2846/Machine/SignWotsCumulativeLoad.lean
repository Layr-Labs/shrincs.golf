import ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeFrame

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeLoad

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeFrame
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsFactorial

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

private def productCode := sign_block_35f4.take 15
private def valuationCode := (sign_block_35f4.drop 16).take 5

shrincs_block productBlock := symRun {} productCode 0x35f4#64 15
shrincs_block valuationBlock := symRun {} valuationCode 0x3634#64 5

abbrev productBits (s : MachineState) : BitVec 128 :=
  (s.getReg .x31 + s.getReg .x8) ++ s.getReg .x9

abbrev loadClobbers := [Reg.x8, .x9, .x18, .x19, .x29, .x30, .x31]

private theorem scale16 (n : Nat) (hn : n ≤ 526) :
    (BitVec.ofNat 64 n <<< 32) >>> 28 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

private theorem low32 (n : Nat) (hn : n ≤ 526) :
    (BitVec.ofNat 64 n <<< 32) >>> 32 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

private theorem table_valid (base n d : Nat) (hb : base = 0x9000 ∨ base = 0xb200)
    (hn : n ≤ 526) (hd : d = 0 ∨ d = 8) :
    accessValid (BitVec.ofNat 64 (base + 16 * n) + BitVec.ofNat 64 d) 8 = true := by
  rw [bv_ofNat_add]
  have hNat : (BitVec.ofNat 64 (base + 16 * n + d)).toNat = base + 16 * n + d :=
    bv_ofNat_toNat_of_lt (by rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;> omega)
  apply accessValid_of_nat <;> rw [hNat] <;> rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;>
    (try unfold MEMORY_BYTES) <;> omega

private theorem of_lwu {s : MachineState} {rd rs : Reg}
    (hf : fetch signImage s = some (.base (.LWU rd rs 0#12)))
    (hv : accessValid (s.getReg rs) 4 = true) :
    Steps signImage s 1 1 ((s.setReg rd ((s.getWord32 (s.getReg rs)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have he : ordinaryStep s (.base (.LWU rd rs 0#12)) =
      some ((s.setReg rd ((s.getWord32 (s.getReg rs)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, signExtend12, hv, execInstrBr]
  exact Steps.step hf he (Steps.refl _)

/-- Load the two factorial entries and the small binomial coefficient for
    one term. The valuation addresses are ready for their byte loads. -/
theorem load (s : MachineState) (b k j : Nat) (hk : k ≤ 22) (hj : j ≤ k) (hb : b + k ≤ 526)
    (hpc : s.pc = 0x35f4#64) (hB : s.getReg .x12 = BitVec.ofNat 64 b)
    (hK : s.getReg .x11 = BitVec.ofNat 64 k)
    (hChoose : s.getReg .x6 = chooseAddress k j)
    (hOddBase : s.getReg .x7 = 0x9000#64) (hInvBase : s.getReg .x28 = 0xb200#64)
    (hValBase : s.getReg .x17 = 0xd000#64) (hTable : TablesAt s) :
    ∃ t, Steps signImage s 21 33 t ∧ t.pc = 0x3648#64 ∧
      productBits t = BitVec.ofNat 128 (oddFactorial (b + k)) * inverse b ∧
      t.getReg .x18 = (BitVec.ofNat 32 (Nat.choose k j)).zeroExtend 64 ∧
      t.getReg .x29 + 1024#64 = valAddress (b + k) ∧ t.getReg .x30 + 1024#64 = valAddress b ∧
      RegsPreserved loadClobbers s t ∧ t.mem = s.mem := by
  let u := productBlock.res.toState s
  have hKBound : k + b ≤ 526 := by omega
  have hOddAddr : (((s.getReg .x11 + s.getReg .x12) <<< 32) >>> 28) + s.getReg .x7 = oddAddress (b + k) := by
    rw [hK, hB, hOddBase, bv_ofNat_add, scale16 _ hKBound, BitVec.add_comm,
      show (0x9000#64 : Word) = BitVec.ofNat 64 0x9000 from rfl, bv_ofNat_add, Nat.add_comm k b]
  have hInvAddr : ((s.getReg .x12 <<< 32) >>> 28) + s.getReg .x28 = invAddress b := by
    rw [hB, hInvBase, scale16 _ (by omega), BitVec.add_comm,
      show (0xb200#64 : Word) = BitVec.ofNat 64 0xb200 from rfl, bv_ofNat_add]
  have hAdd : s.getReg .x12 + s.getReg .x11 = s.getReg .x11 + s.getReg .x12 := BitVec.add_comm _ _
  have hsShift : (s.getReg .x11 <<< 32) + (s.getReg .x12 <<< 32) =
      (s.getReg .x11 + s.getReg .x12) <<< 32 := by
    rw [hK, hB, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    omega
  have h28 : (28#64 : Word).toNat % 64 = 28 := rfl
  have h32 : (32#64 : Word).toNat % 64 = 32 := rfl
  have ho : productBlock.res.obligs s := by
    apply (Oblig.all_iff s _).mpr
    intro o ho
    simp only [productBlock.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl <;>
      simp only [Oblig.holds, E.eval, Addr.eval, BinOp.eval, h28, h32, hsShift, hOddAddr, hInvAddr, hAdd, BitVec.add_zero]
    · exact table_valid 0xb200 b 8 (by decide) (by omega) (by decide)
    · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        table_valid 0xb200 b 0 (by decide) (by omega) (by decide)
    · exact table_valid 0x9000 (b + k) 8 (by decide) hb (by decide)
    · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        table_valid 0x9000 (b + k) 0 (by decide) hb (by decide)
  have hsu := symRun_sound productBlock (CodeAt.sub codeAt_sign_block_35f4 0 15 (by decide)) s hpc ho
  have huReg : RegsPreserved loadClobbers s u := SymState.regsPreserved (st := productBlock.res.st) rfl s _
  have huChoose : u.getReg .x6 = chooseAddress k j := (huReg .x6 (by decide)).trans hChoose
  have hChooseIdx : k * (k + 1) / 2 + j ≤ 275 := by
    have hMul := Nat.mul_le_mul hk (show k + 1 ≤ 23 by omega)
    omega
  have hValid : accessValid (u.getReg .x6) 4 = true := by
    rw [huChoose]
    apply accessValid_of_nat <;>
      rw [chooseAddress, bv_ofNat_toNat_of_lt (by omega)] <;> (try unfold MEMORY_BYTES) <;> omega
  let v := (u.setReg .x18 ((u.getWord32 (u.getReg .x6)).zeroExtend 64)).setPC (u.pc + 4#64)
  have huv : Steps signImage u 1 1 v :=
    of_lwu (CodeAt.fetch_at codeAt_sign_block_35f4 15 _ rfl u rfl) hValid
  have hvC : v.getReg .x18 = (BitVec.ofNat 32 (Nat.choose k j)).zeroExtend 64 := by
    change (u.setReg .x18 _).getReg .x18 = _
    rw [MachineState.getReg_setReg_eq (by decide), huChoose]
    exact congrArg (BitVec.zeroExtend 64) (hTable.choose k hk j hj)
  let t := valuationBlock.res.toState v
  have hvt := symRun_sound valuationBlock (CodeAt.sub codeAt_sign_block_35f4 16 5 (by decide)) v rfl
    (by simp [Result.obligs, valuationBlock.res, Oblig.all])
  have hvReg : RegsPreserved [.x18] u v := by
    intro r hr
    change (u.setReg .x18 _).getReg r = _
    exact MachineState.getReg_setReg_ne u .x18 r _ (fun h => hr (by simp [h]))
  have htReg : RegsPreserved [.x29, .x30, .x31] v t := SymState.regsPreserved (st := valuationBlock.res.st) rfl v _
  have hKeep : RegsPreserved loadClobbers s t :=
    (huReg.trans hvReg (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x)).trans htReg
      (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x)
  refine ⟨t, (hsu.trans huv).trans hvt, rfl, ?_, (htReg .x18 (by decide)).trans hvC, ?_, ?_, hKeep, rfl⟩
  · let al := s.getMem (oddAddress (b + k))
    let ah := s.getMem (oddAddress (b + k) + 8#64)
    let bl := s.getMem (invAddress b)
    let bh := s.getMem (invAddress b + 8#64)
    have hL : t.getReg .x9 = bl * al := by
      change s.getMem ((((s.getReg .x12 <<< 32) >>> 28) + s.getReg .x28)) *
        s.getMem ((((s.getReg .x11 + s.getReg .x12) <<< 32) >>> 28) + s.getReg .x7) = _
      rw [hOddAddr, hInvAddr]
    have hT6 : v.getReg .x31 = bl * ah := by
      change s.getMem (((s.getReg .x12 <<< 32) >>> 28) + s.getReg .x28) *
        s.getMem (((((s.getReg .x11 + s.getReg .x12) <<< 32) >>> 28) + s.getReg .x7) + 8#64) = _
      rw [hOddAddr, hInvAddr]
    have hS0 : v.getReg .x8 = bh * al := by
      change s.getMem ((((s.getReg .x12 <<< 32) >>> 28) + s.getReg .x28) + 8#64) *
        s.getMem ((((s.getReg .x11 + s.getReg .x12) <<< 32) >>> 28) + s.getReg .x7) = _
      rw [hOddAddr, hInvAddr]
    have hS3 : v.getReg .x19 = rv64_mulhu bl al := by
      change rv64_mulhu (s.getMem (((s.getReg .x12 <<< 32) >>> 28) + s.getReg .x28))
        (s.getMem ((((s.getReg .x11 + s.getReg .x12) <<< 32) >>> 28) + s.getReg .x7)) = _
      rw [hOddAddr, hInvAddr]
    have hH : t.getReg .x31 + t.getReg .x8 = bl * ah + rv64_mulhu bl al + bh * al := by
      simp only [t, valuationBlock.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hT6, hS0, hS3]
      rw [BitVec.add_comm (rv64_mulhu bl al)]
    have huMul := SignWotsWords.mul_limbs bh bl ah al
    change (t.getReg .x31 + t.getReg .x8) ++ t.getReg .x9 = BitVec.ofNat 128 (oddFactorial (b + k)) * inverse b
    rw [hH, hL,
      show bl * ah + rv64_mulhu bl al + bh * al = rv64_mulhu bl al + bh * al + bl * ah by ac_rfl, huMul]
    have hA : ah ++ al = BitVec.ofNat 128 (oddFactorial (b + k)) := hTable.odd _ hb
    have hB : bh ++ bl = inverse b := hTable.inv _ (by omega)
    rw [hA, hB, BitVec.mul_comm]
  · change ((s.getReg .x11 + s.getReg .x12) <<< 32) >>> 32 + s.getReg .x17 + 1024#64 = _
    rw [hK, hB, hValBase, bv_ofNat_add, low32 _ hKBound, BitVec.add_assoc,
      show (0xd000#64 : Word) + 1024#64 = BitVec.ofNat 64 0xd400 from rfl,
      bv_ofNat_add, Nat.add_comm (k + b), Nat.add_comm k b]
  · change ((s.getReg .x12 <<< 32) >>> 32) + s.getReg .x17 + 1024#64 = _
    rw [hB, hValBase, low32 _ (by omega), BitVec.add_assoc,
      show (0xd000#64 : Word) + 1024#64 = BitVec.ofNat 64 0xd400 from rfl, bv_ofNat_add, Nat.add_comm]

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeLoad
