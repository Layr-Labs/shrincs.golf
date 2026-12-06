import ShrincsGolfCandidate.F139_2846.Machine.SignTailLimbs

namespace ShrincsGolfCandidate.F139_2846.Machine.SignTailPush

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub

set_option maxRecDepth 8000

private def productCode := (sign_block_3734.drop 1).take 2
private def nextCode := (sign_block_3734.drop 4).take 4

shrincs_block enterBlock := symRun {} sign_block_371c sign_pc_tail_push 7
shrincs_block productBlock := symRun {} productCode 0x3738#64 3
shrincs_block nextBlock := symRun {} nextCode 0x3744#64 5

private theorem load (s : MachineState) (p : Word) (hp : s.getReg .x10 = p)
    (hv : accessValid p 4 = true) (hpc : s.pc = 0x3734#64) :
    Steps signImage s 1 1 ((s.setReg .x14 ((s.getWord32 p).zeroExtend 64)).setPC 0x3738#64) := by
  have hf : fetch signImage s = some (.base (.LWU .x14 .x10 0#12)) :=
    (CodeAt.fetch_at codeAt_sign_block_3734 0 _ rfl s hpc).trans rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (show classify (.base (.LWU .x14 .x10 0#12)) =
    some (.load .wu .x14 .x10 0#64) from rfl)]
  simp [Micro.exec, LoadKind.read, LoadKind.width, hp, hv, hpc]

private theorem store (s : MachineState) (p : Word) (hp : s.getReg .x10 = p)
    (hv : accessValid p 4 = true) (hpc : s.pc = 0x3740#64) :
    Steps signImage s 1 1 ((s.setWord32 p ((s.getReg .x13).truncate 32)).setPC 0x3744#64) := by
  have hf : fetch signImage s = some (.base (.SW .x10 .x13 0#12)) :=
    (CodeAt.fetch_at codeAt_sign_block_3734 3 _ rfl s hpc).trans rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (show classify (.base (.SW .x10 .x13 0#12)) =
    some (.store .w .x10 .x13 0#64) from rfl)]
  simp [Micro.exec, StoreKind.write, StoreKind.width, hp, hv, hpc]

abbrev loopClobbers : List Reg := [.x10, .x12, .x13, .x14]

/-- Run one limb update with the exact stored limb, carry and branch target. -/
theorem step (s : MachineState) (p : Word) (radix carry : Nat) (count : Word)
    (hpc : s.pc = 0x3734#64) (hp : s.getReg .x10 = p) (hv : accessValid p 4 = true)
    (hr : radix ≤ SignTailLimbs.base) (hc : carry < radix)
    (hRadix : s.getReg .x11 = BitVec.ofNat 64 radix)
    (hCount : s.getReg .x12 = count) (hCarry : s.getReg .x13 = BitVec.ofNat 64 carry) :
    let wide := (s.getWord32 p).toNat * radix + carry
    ∃ t, Steps signImage s 8 11 t ∧
      t.pc = (if count = 1#64 then 0x3754#64 else 0x3734#64) ∧
      t.getReg .x10 = p + 4#64 ∧ t.getReg .x12 = count - 1#64 ∧
      t.getReg .x13 = BitVec.ofNat 64 (wide / SignTailLimbs.base) ∧
      RegsPreserved loopClobbers s t ∧ t.mem = (s.setWord32 p (BitVec.ofNat 32 wide)).mem := by
  let digit := s.getWord32 p
  let u := (s.setReg .x14 (digit.zeroExtend 64)).setPC 0x3738#64
  have hsu := load s p hp hv hpc
  have hprod : CodeAt signImage 0x3738#64 productCode :=
    sign_codeAt_slice 2510 2 (by rw [signCode_length]; decide)
  have ho : productBlock.res.obligs u := by simp [Result.obligs, productBlock.res, Oblig.all]
  let v := productBlock.res.toState u
  have huv := symRun_sound productBlock hprod u rfl ho
  have hvVal : v.getReg .x13 = digit.zeroExtend 64 * BitVec.ofNat 64 radix + BitVec.ofNat 64 carry := by
    change digit.zeroExtend 64 * s.getReg .x11 + s.getReg .x13 = _
    rw [hRadix, hCarry]
  have hvPtr : v.getReg .x10 = p := hp
  let w := (v.setWord32 p ((v.getReg .x13).truncate 32)).setPC 0x3744#64
  have hvw := store v p hvPtr hv rfl
  let t := nextBlock.res.toState w
  have hnext : CodeAt signImage 0x3744#64 nextCode :=
    sign_codeAt_slice 2513 4 (by rw [signCode_length]; decide)
  have ho' : nextBlock.res.obligs w := by simp [Result.obligs, nextBlock.res, Oblig.all]
  have hwt := symRun_sound nextBlock hnext w rfl ho'
  obtain ⟨hl, hh⟩ := SignTailLimbs.update_word radix carry digit hr hc
  have hcnt : t.getReg .x12 = count - 1#64 := by
    change s.getReg .x12 + (-1#64) = _
    rw [hCount, BitVec.sub_eq_add_neg]
  refine ⟨t, hsu.trans (huv.trans (hvw.trans hwt)), ?_, ?_, hcnt, ?_, ?_, ?_⟩
  · have hb : t.pc = (if t.getReg .x12 = 0#64 then 0x3754#64 else 0x3734#64) := by
      simp only [t, Result.toState_pc, Result.toState_getReg, nextBlock.res, E.eval, RegFile.get,
        CmpOp.eval, BinOp.eval]
      by_cases h : w.getReg .x12 + (-1#64) = 0#64 <;> simp [h]
    have he : count - 1#64 = 0#64 ↔ count = 1#64 := by
      constructor
      · intro h
        have h' := congrArg (fun c : Word => c + 1#64) h
        simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using h'
      · rintro rfl
        rfl
    rw [hb, hcnt]
    simp only [he]
  · change s.getReg .x10 + 4#64 = _
    rw [hp]
  · change v.getReg .x13 >>> 32 = _
    rw [hvVal]
    exact hh
  · intro r hr'
    have h₀ : u.getReg r = s.getReg r := by
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
      intro he
      exact hr' (by simp [he])
    have h₁ : RegsPreserved loopClobbers u v :=
      SymState.regsPreserved (st := productBlock.res.st) rfl u _
    have h₂ : RegsPreserved loopClobbers w t :=
      SymState.regsPreserved (st := nextBlock.res.st) rfl w _
    exact (h₂ r hr').trans ((h₁ r hr').trans h₀)
  · change (v.setWord32 p ((v.getReg .x13).truncate 32)).mem = _
    rw [hvVal, hl]
    rfl

/-- Set up the fixed 44-limb multiplication with an unsigned radix and digit. -/
theorem enter (s : MachineState) (p : Word) (radix digit : Nat)
    (hpc : s.pc = sign_pc_tail_push) (hp : s.getReg .x10 = p)
    (hr : radix < SignTailLimbs.base) (hd : digit < radix)
    (hRadix : s.getReg .x11 = BitVec.ofNat 64 radix)
    (hDigit : s.getReg .x12 = BitVec.ofNat 64 digit) :
    ∃ t, Steps signImage s 6 6 t ∧ t.pc = 0x3734#64 ∧
      t.getReg .x10 = p ∧ t.getReg .x11 = BitVec.ofNat 64 radix ∧
      t.getReg .x12 = 44#64 ∧ t.getReg .x13 = BitVec.ofNat 64 digit ∧
      RegsPreserved [.x11, .x12, .x13] s t ∧ t.mem = s.mem := by
  have ho : enterBlock.res.obligs s := by simp [Result.obligs, enterBlock.res, Oblig.all]
  have hnormalize (n : Nat) (hn : n < SignTailLimbs.base) :
      ((BitVec.ofNat 64 n <<< 32) >>> 32) = BitVec.ofNat 64 n := by
    have h64 : n < 2 ^ 64 := hn.trans (by decide)
    apply BitVec.eq_of_toNat_eq
    rw [bv_shl_shr_toNat _ _ (by decide), bv_ofNat_toNat_of_lt h64, Nat.mod_eq_of_lt hn]
  refine ⟨_, symRun_sound enterBlock codeAt_sign_block_371c s hpc ho, rfl, hp, ?_, rfl, ?_, ?_, rfl⟩
  · change (s.getReg .x11 <<< 32) >>> 32 = _
    rw [hRadix, hnormalize radix hr]
  · change (s.getReg .x12 <<< 32) >>> 32 = _
    rw [hDigit, hnormalize digit (hd.trans hr)]
  · exact SymState.regsPreserved (st := enterBlock.res.st) rfl s _

end ShrincsGolfCandidate.F139_2846.Machine.SignTailPush
