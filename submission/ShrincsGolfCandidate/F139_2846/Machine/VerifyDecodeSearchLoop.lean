import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSearchChoose

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSearchLoop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open private chooseFloor choose_mono from ShrincsGolfCandidate.F139_2846.Simplex

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

private abbrev word := BitVec.ofNat 64

structure At (s : MachineState) (k : Fin 4) (lo hi rank : Nat) : Prop where
  pc : s.pc = 0x172c#64
  order : s.getReg .x5 = word (k.val + 1)
  factors : s.getReg .x10 = word k.val
  one : s.getReg .x12 = 1#64
  two : s.getReg .x13 = 2#64
  three : s.getReg .x14 = 3#64
  residual : s.getReg .x28 = word rank
  upper : s.getReg .x29 = word hi
  lower : s.getReg .x30 = word lo

private def compareCode := verify_block_1794.drop 1
private theorem compareCodeAt : CodeAt verifyImage 0x1798#64 compareCode :=
  verify_codeAt_slice 486 1 (by rw [verifyCode_length]; decide)
shrincs_block compareBlock := symRun {} compareCode 0x1798#64 2
shrincs_block narrowBlock := symRun {} verify_block_179c 0x179c#64 4

private theorem narrow (s : MachineState) (lo hi mid rank count : Nat)
    (hr : rank < 2 ^ 64) (hc : count < 2 ^ 64)
    (hpc : s.pc = 0x1798#64) (h7 : s.getReg .x7 = word lo)
    (h28 : s.getReg .x28 = word rank) (h29 : s.getReg .x29 = word hi)
    (h30 : s.getReg .x30 = word mid) (h31 : s.getReg .x31 = word count) :
    ∃ k t, k ≤ 4 ∧ Steps verifyImage s k k t ∧ t.pc = 0x172c#64 ∧
      t.getReg .x29 = word (if count ≤ rank then hi else mid) ∧
      t.getReg .x30 = word (if count ≤ rank then mid else lo) ∧ t.mem = s.mem ∧
      RegsPreserved [.x29, .x30] s t := by
  let u := compareBlock.res.toState s
  have hsu := symRun_sound compareBlock compareCodeAt s hpc (by simp [compareBlock.res, Result.obligs, Oblig.all])
  have huPc : u.pc = if count ≤ rank then 0x172c#64 else 0x179c#64 := by
    change (if !(s.getReg .x28).ult (s.getReg .x31) then 0x172c#64 else 0x179c#64) = _
    rw [h28, h31]
    have hLess : (word rank).ult (word count) = true ↔ rank < count := by
      rw [BitVec.ult_iff_toNat_lt, bv_ofNat_toNat_of_lt hr, bv_ofNat_toNat_of_lt hc]
    by_cases h : count ≤ rank
    · rw [if_pos h, Bool.eq_false_iff.mpr (mt hLess.mp (by omega))]
      rfl
    · rw [if_neg h, hLess.mpr (by omega)]
      rfl
  by_cases h : count ≤ rank
  · simp only [if_pos h] at huPc ⊢
    exact ⟨1, u, by decide, hsu, huPc, h29, h30, rfl, SymState.regsPreserved (st := compareBlock.res.st) rfl s _⟩
  · simp only [if_neg h] at huPc ⊢
    let t := narrowBlock.res.toState u
    have hut := symRun_sound narrowBlock codeAt_verify_block_179c u huPc
      (by simp [narrowBlock.res, Result.obligs, Oblig.all])
    have hru : RegsPreserved [.x29, .x30] s u :=
      SymState.regsPreserved (st := compareBlock.res.st) rfl s _
    have hrt : RegsPreserved [.x29, .x30] u t :=
      SymState.regsPreserved (st := narrowBlock.res.st) rfl u _
    exact ⟨4, t, le_rfl, hsu.trans hut, rfl, h30, h7, rfl, hru.trans hrt (fun _ h => h) (fun _ h => h)⟩

abbrev clobbers : List Reg := [.x7, .x20, .x21, .x29, .x30, .x31]

theorem choose_bound (n : Nat) (k : Fin 4) (hn : n ≤ 269) : n.choose (k.val + 1) < 2 ^ 64 :=
  ((choose_mono (k.val + 1)) hn).trans_lt (by
    change (269 : Nat).choose (k.val + 1) < 2 ^ 64
    rw [Nat.choose_eq_descFactorial_div_factorial]
    fin_cases k <;> decide)

/-- Follow the machine's binary search, halving the interval on each
    comparison until the lower bar can be returned. -/
theorem loop (s : MachineState) (k : Fin 4) (lo hi rank fuel : Nat)
    (hlo : k.val ≤ lo) (hGap : lo < hi) (hhi : hi ≤ 269) (hr : rank < 2 ^ 64)
    (hFuel : hi - lo ≤ 2 ^ fuel) (hs : At s k lo hi rank) :
    ∃ steps cycles t, steps ≤ cycles ∧ cycles ≤ 46 * fuel + 4 ∧
      Steps verifyImage s steps cycles t ∧ t.pc = 0x17a8#64 ∧
      t.getReg .x7 = word (chooseFloor (k.val + 1) lo hi rank) ∧ t.mem = s.mem ∧
      RegsPreserved clobbers s t := by
  induction fuel generalizing s lo hi with
  | zero =>
    have hEnd : ¬ lo + 1 < hi := by omega
    obtain ⟨t, hst, htPc, ht7, _, htMem, htReg⟩ :=
      VerifyDecodeSearchHead.head s lo hi hGap hhi hs.pc hs.upper hs.lower
    refine ⟨4, 4, t, le_rfl, by decide, hst, htPc.trans (if_neg hEnd), ?_, htMem, ?_⟩
    · rw [chooseFloor, dif_neg hEnd]
      exact ht7
    · exact htReg.mono (by decide)
  | succ fuel ih =>
    obtain ⟨u, hsu, huPc, hu7, _, huMem, huReg⟩ :=
      VerifyDecodeSearchHead.head s lo hi hGap hhi hs.pc hs.upper hs.lower
    by_cases hGap' : lo + 1 < hi
    · let mid := (lo + hi) / 2
      have hmidLo : lo < mid := by dsimp [mid]; omega
      have hmidHi : mid < hi := by dsimp [mid]; omega
      have hmidK : k.val + 1 ≤ mid := by omega
      have hu5 := (huReg .x5 (by decide)).trans hs.order
      have hu29 := (huReg .x29 (by decide)).trans hs.upper
      obtain ⟨v, huv, hvPc, hv20, hv30, hvMem, hvReg⟩ :=
        VerifyDecodeSearchHead.midpoint u (k.val + 1) lo hi (by omega) hGap' hhi
          (huPc.trans (if_pos hGap')) hu5 hu7 hu29
      have hvFrom (r : Reg) (h₁ : r ∉ [.x20, .x30]) (h₂ : r ∉ [.x7, .x30, .x31]) :
          v.getReg r = s.getReg r := (hvReg r h₁).trans (huReg r h₂)
      obtain ⟨a, b, w, hab, hb, hvw, hwPc, hw31, hwMem, hwRegs⟩ :=
        VerifyDecodeSearchChoose.run v k mid (lo + hi) (by omega) hmidK (by omega) rfl hvPc
          ((hvFrom .x5 (by decide) (by decide)).trans hs.order)
          ((hvFrom .x10 (by decide) (by decide)).trans hs.factors)
          ((hvFrom .x12 (by decide) (by decide)).trans hs.one)
          ((hvFrom .x13 (by decide) (by decide)).trans hs.two)
          ((hvFrom .x14 (by decide) (by decide)).trans hs.three) hv20 hv30
      have hwr (r : Reg) (h₀ : r ∉ VerifyDecodeSearchChoose.clobbers)
          (h₁ : r ∉ [.x20, .x30]) (h₂ : r ∉ [.x7, .x30, .x31]) :
          w.getReg r = s.getReg r := (hwRegs r h₀).trans (hvFrom r h₁ h₂)
      let count := mid.choose (k.val + 1)
      obtain ⟨c, x, hc, hwx, hxPc, hx29, hx30, hxMem, hxRegs⟩ :=
        narrow w lo hi mid rank count hr (choose_bound mid k (by omega)) hwPc
          ((hwRegs .x7 (by decide)).trans ((hvReg .x7 (by decide)).trans hu7))
          ((hwr .x28 (by decide) (by decide) (by decide)).trans hs.residual)
          ((hwr .x29 (by decide) (by decide) (by decide)).trans hs.upper)
          ((hwRegs .x30 (by decide)).trans hv30) hw31
      let low := if count ≤ rank then mid else lo
      let high := if count ≤ rank then hi else mid
      have hxFrom (r : Reg) (h₀ : r ∉ [.x29, .x30]) (h₁ : r ∉ VerifyDecodeSearchChoose.clobbers)
          (h₂ : r ∉ [.x20, .x30]) (h₃ : r ∉ [.x7, .x30, .x31]) :
          x.getReg r = s.getReg r := (hxRegs r h₀).trans (hwr r h₁ h₂ h₃)
      have hx : At x k low high rank :=
        ⟨hxPc, (hxFrom .x5 (by decide) (by decide) (by decide) (by decide)).trans hs.order,
          (hxFrom .x10 (by decide) (by decide) (by decide) (by decide)).trans hs.factors,
          (hxFrom .x12 (by decide) (by decide) (by decide) (by decide)).trans hs.one,
          (hxFrom .x13 (by decide) (by decide) (by decide) (by decide)).trans hs.two,
          (hxFrom .x14 (by decide) (by decide) (by decide) (by decide)).trans hs.three,
          (hxFrom .x28 (by decide) (by decide) (by decide) (by decide)).trans hs.residual, hx29, hx30⟩
      have hSplit : k.val ≤ low ∧ low < high ∧ high ≤ 269 ∧ high - low ≤ 2 ^ fuel := by
        dsimp only [low, high, mid] at *
        rw [pow_succ] at hFuel
        split <;> omega
      obtain ⟨d, e, t, hde, he, hxt, htPc, ht7, htMem, htRegs⟩ :=
        ih x low high hSplit.1 hSplit.2.1 hSplit.2.2.1 hSplit.2.2.2 hx
      refine ⟨4 + 3 + a + c + d, 4 + 3 + b + c + e, t, by omega, by omega,
        ((((hsu.trans huv).trans hvw).trans hwx).trans hxt), htPc, ?_,
        htMem.trans (hxMem.trans (hwMem.trans (hvMem.trans huMem))), ?_⟩
      · rw [chooseFloor, dif_pos hGap']
        change t.getReg .x7 = word (if count ≤ rank then chooseFloor (k.val + 1) mid hi rank
          else chooseFloor (k.val + 1) lo mid rank)
        by_cases hp : count ≤ rank
        · simpa only [low, high, if_pos hp] using ht7
        · simpa only [low, high, if_neg hp] using ht7
      · intro r hr
        simp only [clobbers, List.mem_cons, List.mem_singleton, not_or] at hr
        exact (htRegs r (by simpa only [clobbers, List.mem_cons, List.mem_singleton, not_or] using hr)).trans
          (hxFrom r (by simp [hr.2.2.2.1, hr.2.2.2.2.1])
            (by simp [VerifyDecodeSearchChoose.clobbers, hr.2.1, hr.2.2.1, hr.2.2.2.2.2])
            (by simp [hr.2.1, hr.2.2.2.2.1])
            (by simp [hr.1, hr.2.2.2.2.1, hr.2.2.2.2.2]))
    · refine ⟨4, 4, u, le_rfl, by omega, hsu, huPc.trans (if_neg hGap'), ?_, huMem, huReg.mono (by decide)⟩
      rw [chooseFloor, dif_neg hGap']
      exact hu7

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSearchLoop
