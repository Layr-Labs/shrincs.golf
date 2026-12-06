import ShrincsGolfCandidate.F139_2846.Machine.SignHtOuterCalls
import ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRodata
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankRun

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtComplete

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Digits Rv Base Images AutoLayout CommonSub SignHtOuter
open SignStart (stack)
open SignWotsCumulativeFrame (TablesAt)

open private stripTwos oddFactorial valuation inverseFrom from
  ShrincsGolfCandidate.F139_2846.Machine.SignHtOuterCalls

private theorem strip_eq (fuel n : Nat) :
    stripTwos fuel n = SignWotsFactorial.strip fuel n := by
  induction fuel generalizing n with
  | zero => rfl
  | succ fuel ih => simp only [stripTwos, SignWotsFactorial.strip, ih]

private theorem odd_eq (n : Nat) : oddFactorial n = SignWotsFactorial.oddFactorial n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [oddFactorial, SignWotsFactorial.oddFactorial, SignWotsFactorial.parts, strip_eq, ih]

private theorem valuation_eq (n : Nat) : valuation n = SignWotsFactorial.valuation n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [valuation, SignWotsFactorial.valuation, SignWotsFactorial.parts, strip_eq, ih]

private theorem inverse_eq (n : Nat) : inverseFrom n = SignWotsFactorial.inverseFrom n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [inverseFrom, SignWotsFactorial.inverseFrom, SignWotsFactorial.parts, strip_eq, ih]

private theorem factorialsAt {s : MachineState} (t : TablesAt s) : FactorialsAt s := by
  exact ⟨fun n hn => by rw [odd_eq]; exact t.odd n hn,
    fun n hn => by rw [inverse_eq]; exact t.inv n hn,
    fun n hn => by rw [valuation_eq]; exact t.val n hn⟩

private theorem fullTables {s : MachineState} (h : FactorialsAt s)
    (hr : RodataAt signImage s) : TablesAt s := by
  exact ⟨fun n hn => by simpa only [SignWotsCumulativeFrame.wordAt, ← odd_eq] using h.odd n hn,
    fun n hn => by
      simpa only [SignWotsCumulativeFrame.wordAt, SignWotsFactorial.inverse, ← inverse_eq] using h.inv n hn,
    fun n hn => by simpa only [← valuation_eq] using h.val n hn, SignHtCompleteRodata.choose hr⟩

/-- On an initialized signer state the inverse seed and binomial table are available. -/
theorem prepare_factorials (s : MachineState) (hpc : s.pc = sign_pc_prepare_factorials)
    (hr : RodataAt signImage s) :
    ∃ k c t, k ≤ 100_000 ∧ c ≤ 100_000 ∧ Steps signImage s k c t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ FactorialsAt t ∧
      RegsPreserved calleeClobbers s t ∧ MemEqOutside factorialRange s t := by
  obtain ⟨k, c, t, hk, hc, hst, htPc, ht, htRegs, htMem⟩ := SignHtCompleteRodata.prepare s hpc hr
  refine ⟨k, c, t, by omega, by omega, hst, htPc, factorialsAt ht,
    htRegs.mono (fun _ hz => reg_mem_of_subset (by decide) hz), ?_⟩
  apply htMem.mono
  intro a ha r he
  have hh := ha (0x9000, 0xd610) (by decide)
  simp only [SignWotsFactorialPrepare.frame, SignWotsFactorialPrepare.ascFrame,
    SignWotsFactorialPrepare.descFrame, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> simp only [Prod.fst, Prod.snd] at hh ⊢ <;> omega

theorem unrank_wots : UnrankRun := by
  intro s l rank h hF hr
  let p : Word := 0xfff570#64
  let q : Word := 0xfff550#64
  have layout : SignWotsUnrankRun.Layout q p := by
    exact ⟨by decide, by decide, by decide, by decide, rfl, rfl⟩
  have hRank : (s.getReg .x12 ++ s.getReg .x11) = BitVec.ofNat 128 rank.val := by
    apply BitVec.eq_of_toNat_eq
    rw [h.rankValue, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (rank.isLt.trans_le (by fin_cases l <;> decide : layerCount l ≤ 2 ^ 128))]
  obtain ⟨n, c, t, hn, hc, hst, htPc, _, htD, htReg, htMem⟩ :=
    SignWotsUnrankRun.run s p q digitsSlot l rank layout (by decide)
      (by fin_cases l <;> decide) h.pc h.sp h.layer h.digits hRank
      (SignHtCompleteRodata.parameters hr l) (fullTables hF hr)
  refine ⟨n, c, t, hn.trans (by decide), hc.trans (by decide), hst, htPc, htD, htReg, ?_⟩
  apply htMem.mono
  intro a ha r he
  simp only [SignWotsUnrankRun.frame, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · have hOut := ha (0xffe000, 0xfff5e0) (by decide)
    change a.toNat < 0xffe000 ∨ 0xfff5e0 ≤ a.toNat at hOut
    change a.toNat < 0xfff550 ∨ 0xfff5e0 ≤ a.toNat
    omega
  · have hOut := ha (0xfff630, 0xfff650) (by decide)
    have hEnd : SignWotsUnrankRun.dwordEnd digitsSlot (htL l) ≤ 0xfff650 := by
      fin_cases l <;> decide
    change a.toNat < 0xfff630 ∨ 0xfff650 ≤ a.toNat at hOut
    change a.toNat < 0xfff630 ∨ SignWotsUnrankRun.dwordEnd digitsSlot (htL l) ≤ a.toNat
    omega

end ShrincsGolfCandidate.F139_2846.Machine.SignHtComplete
