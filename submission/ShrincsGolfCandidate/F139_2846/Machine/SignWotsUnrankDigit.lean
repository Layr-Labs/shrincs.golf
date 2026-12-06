import ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankLoop

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankDigit

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankLoop (subw_ofNat)
open private rankBits remembered from ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankLoop
open private sub_limb from ShrincsGolfCandidate.F139_2846.Machine.SignWotsRankRun

set_option maxRecDepth 8000

private def residualCode := sign_block_2220.take 5
private def digitTailCode := (sign_block_2220.drop 6).take 3

shrincs_block residualBlock := symRun {} residualCode 0x2220#64 5
shrincs_block digitTail := symRun {} digitTailCode 0x2238#64 3
shrincs_block countBlock := symRun {} sign_block_216c 0x216c#64 2

abbrev commitClobbers := [Reg.x9, .x10, .x11, .x13, .x18, .x23]

/-- Subtract the bucket prefix count, store the chosen digit, and continue
    with the new sum, residual rank, and next output byte. -/
theorem commit (s : MachineState) (p dst : Word) (sum d : Nat) (rank skip : BitVec 128)
    (hpc : s.pc = 0x2220#64) (hsp : s.getReg .x2 = p)
    (hdst : s.getMem p = dst) (hStack : accessValid p 8 = true) (hDst : accessValid dst 1 = true)
    (hD : s.getReg .x8 = BitVec.ofNat 64 d) (hSum : s.getReg .x23 = BitVec.ofNat 64 sum)
    (hle : d ≤ sum) (hmax : sum ≤ 506)
    (hr : rankBits s = rank) (hskip : remembered s = skip) :
    ∃ t, Steps signImage s 9 9 t ∧ t.pc = 0x216c#64 ∧
      rankBits t = rank - skip ∧ t.getReg .x23 = BitVec.ofNat 64 (sum - d) ∧
      t.getReg .x13 = dst + 1#64 ∧ t.getByte dst = BitVec.ofNat 8 d ∧
      RegsPreserved commitClobbers s t ∧
      (∀ a, a ≠ alignToDword dst → t.getMem a = s.getMem a) ∧
      (∀ a ≠ dst, t.getByte a = s.getByte a) := by
  let u := residualBlock.res.toState s
  have hsu := symRun_sound residualBlock (CodeAt.sub codeAt_sign_block_2220 0 5 (by decide)) s hpc (by
    simp [Result.obligs, residualBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp, hStack])
  have huDiff : rankBits u = rank - skip := by
    change ((s.getReg .x18 - s.getReg .x24 -
      (if (s.getReg .x9).ult (s.getReg .x27) then 1#64 else 0#64)) ++ (s.getReg .x9 - s.getReg .x27)) =
      rank - skip
    rw [sub_limb, ← hr, ← hskip]
  have huDst : u.getReg .x10 = dst := by
    change s.getMem (s.getReg .x2) = dst
    rw [hsp, hdst]
  have huReg : RegsPreserved commitClobbers s u :=
    SymState.regsPreserved (st := residualBlock.res.st) rfl s _
  have huFetch : fetch signImage u = some (.base (.SB .x10 .x8 0#12)) :=
    CodeAt.fetch_at codeAt_sign_block_2220 5 _ rfl u rfl
  have hAddr : u.getReg .x10 + signExtend12 0#12 = dst := by
    change u.getReg .x10 + 0#64 = dst
    rw [BitVec.add_zero, huDst]
  let v := (u.setByte (u.getReg .x10 + signExtend12 0#12) ((u.getReg .x8).truncate 8)).setPC (u.pc + 4#64)
  have huv : Steps signImage u 1 1 v := Steps.of_sb huFetch (by rw [hAddr]; exact hDst)
  let t := digitTail.res.toState v
  have hvt := symRun_sound digitTail (CodeAt.sub codeAt_sign_block_2220 6 3 (by decide)) v rfl
    (by simp [Result.obligs, digitTail.res, Oblig.all])
  have htReg : RegsPreserved [.x13, .x23] v t := SymState.regsPreserved (st := digitTail.res.st) rfl v _
  have hNat : (u.getReg .x8).truncate 8 = BitVec.ofNat 8 d := by
    rw [huReg .x8 (by decide), hD]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hMem : t.mem = (u.setByte dst (BitVec.ofNat 8 d)).mem := by
    change (u.setByte _ _).mem = _
    rw [hAddr, hNat]
  refine ⟨t, (hsu.trans huv).trans hvt, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hh : rankBits t = rankBits u := by
      unfold rankBits
      rw [htReg .x18 (by decide), htReg .x9 (by decide)]
      rfl
    exact hh.trans huDiff
  · change BinOp.eval (.w .sub) (u.getReg .x23) (u.getReg .x8) = _
    rw [show u.getReg .x23 = s.getReg .x23 from rfl, huReg .x8 (by decide), hSum, hD]
    exact subw_ofNat sum d hle hmax
  · change u.getReg .x10 + 1#64 = _
    rw [huDst]
  · have hOut : t.getByte dst = (u.setByte dst (BitVec.ofNat 8 d)).getByte dst := by
      simp only [MachineState.getByte, MachineState.getMem, hMem]
    exact hOut.trans (getByte_setByte_eq _ _ _)
  · intro r hr
    rw [htReg r (fun x => hr (reg_mem_of_subset (by decide) x))]
    exact huReg r hr
  · intro a ha
    trans (u.setByte dst (BitVec.ofNat 8 d)).getMem a
    · simp only [MachineState.getMem, hMem]
    · simp only [MachineState.setByte]
      rw [MachineState.getMem_setMem_ne ha]
      rfl
  · intro a ha
    trans (u.setByte dst (BitVec.ofNat 8 d)).getByte a
    · simp only [MachineState.getByte, MachineState.getMem, hMem]
    · exact getByte_setByte_ne _ _ _ _ ha

/-- Decrement the suffix count and dispatch to the final digit when empty. -/
theorem decrement (s : MachineState) (n : Nat) (hn : 0 < n) (hmax : n ≤ 23)
    (hpc : s.pc = 0x216c#64) (hN : s.getReg .x20 = BitVec.ofNat 64 n) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = (if n = 1 then 0x2244#64 else 0x2174#64) ∧
      t.getReg .x20 = BitVec.ofNat 64 (n - 1) ∧ RegsPreserved [.x20] s t ∧ t.mem = s.mem := by
  let t := countBlock.res.toState s
  have htN : t.getReg .x20 = BitVec.ofNat 64 (n - 1) := by
    change BinOp.eval (.w .add) (s.getReg .x20) 0xffffffffffffffff#64 = _
    rw [hN]
    interval_cases n <;> decide
  refine ⟨t, symRun_sound countBlock codeAt_sign_block_216c s hpc (by simp [Result.obligs, countBlock.res, Oblig.all]),
    ?_, htN, SymState.regsPreserved (st := countBlock.res.st) rfl s _, rfl⟩
  change (if CmpOp.eval .eq (t.getReg .x20) 0#64 then _ else _) = _
  rw [htN]
  simp only [E.eval]
  interval_cases n <;> decide

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankDigit
