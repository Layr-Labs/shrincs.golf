import ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeEnter
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeTerm
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeLoad

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeFrame
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeMath
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulative (cumulative)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsFactorial
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeLoad (productBits)

open private read_values from ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeTerm
open private resultBits from ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankLoop

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

abbrev termClobbers : List Reg := [.x8, .x9, .x13, .x14, .x18, .x19, .x29, .x30, .x31]
abbrev loopClobbers : List Reg := [.x6, .x12, .x15] ++ termClobbers

structure LoopAt (s : MachineState) (w k sum b j : Nat) : Prop where
  wReg : s.getReg .x10 = BitVec.ofNat 64 w
  kReg : s.getReg .x11 = BitVec.ofNat 64 k
  boundReg : s.getReg .x12 = BitVec.ofNat 64 b
  kSaved : s.getReg .x16 = BitVec.ofNat 64 k
  indexReg : s.getReg .x15 = BitVec.ofNat 64 j
  valK : s.getReg .x5 = (BitVec.ofNat 8 (valuation k)).zeroExtend 64
  value : acc s = accumulate w k sum j
  choose : s.getReg .x6 = chooseAddress k j
  odds : s.getReg .x7 = 0x9000#64
  inverses : s.getReg .x28 = 0xb200#64
  valuations : s.getReg .x17 = 0xd000#64

private theorem tables_eq {s t : MachineState} (h : TablesAt s) (hm : t.mem = s.mem) : TablesAt t :=
  ⟨by simpa only [wordAt, MachineState.getMem, hm] using h.odd,
    by simpa only [wordAt, MachineState.getMem, hm] using h.inv,
    by simpa only [MachineState.getByte, MachineState.getMem, hm] using h.val,
    by simpa only [MachineState.getWord32, MachineState.getMem, hm] using h.choose⟩

private theorem eq_word (i j : Nat) (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) :
    BitVec.ofNat 64 i = BitVec.ofNat 64 j ↔ i = j := by
  constructor
  · intro h
    have hh := congrArg BitVec.toNat h
    rwa [bv_ofNat_toNat_of_lt hi, bv_ofNat_toNat_of_lt hj] at hh
  · rintro rfl
    rfl

private theorem signed_term (s : MachineState) (j : Nat) (x : BitVec 128)
    (hpc : s.pc = (if j % 2 = 0 then 0x36a0#64 else 0x3690#64))
    (hTerm : SignWotsCumulativeStep.termBits s = x) :
    ∃ n t, n ≤ 4 ∧ Steps signImage s n n t ∧ t.pc = 0x36a0#64 ∧
      SignWotsCumulativeStep.termBits t = (if j % 2 = 0 then x else -x) ∧
      RegsPreserved [.x29, .x30, .x31] s t ∧ t.mem = s.mem := by
  by_cases he : j % 2 = 0
  · rw [if_pos he] at hpc ⊢
    exact ⟨0, s, by decide, Steps.refl s, hpc, hTerm, RegsPreserved.refl _ _, rfl⟩
  · rw [if_neg he] at hpc ⊢
    obtain ⟨t, hst, htPc, htTerm, htReg, htMem⟩ := SignWotsCumulativeStep.negate s hpc
    exact ⟨4, t, le_rfl, hst, htPc, htTerm.trans (congrArg (fun x => -x) hTerm), htReg, htMem⟩

private theorem term_run (s : MachineState) (w k sum b j : Nat) (hk : k ≤ 22) (hj : j ≤ k)
    (hn : sum + k ≤ 526) (hb : b + j * w = sum)
    (hpc : s.pc = 0x35f4#64) (h : LoopAt s w k sum b j) (ht : TablesAt s) :
    ∃ n c t, n ≤ 48 ∧ c ≤ 69 ∧ Steps signImage s n c t ∧
      t.pc = (if j = k then 0x36c8#64 else 0x36b4#64) ∧
      acc t = accumulate w k sum (j + 1) ∧ RegsPreserved termClobbers s t ∧ t.mem = s.mem := by
  obtain ⟨u, hsu, huPc, huProd, huChoose, huValN, huValB, huReg, huMem⟩ :=
    SignWotsCumulativeLoad.load s b k j hk hj (by omega) hpc h.boundReg h.kReg h.choose h.odds h.inverses h.valuations ht
  have huTable := tables_eq ht huMem
  obtain ⟨v, huv, hvPc, hvN, hvB, hvReg, hvMem⟩ :=
    read_values u b k (by omega) huPc huValN huValB huTable
  have hvProd : productBits v = BitVec.ofNat 128 (oddFactorial (b + k)) * inverse b := by
    unfold productBits
    rw [hvReg .x31 (by decide), hvReg .x8 (by decide), hvReg .x9 (by decide)]
    exact huProd
  obtain ⟨x, hvx, hxPc, hxTerm, hxReg, hxMem⟩ :=
    SignWotsCumulativeTerm.compute v b k j hk hj (by omega) hvPc hvN hvB
      ((hvReg .x5 (by decide)).trans ((huReg .x5 (by decide)).trans h.valK))
      ((hvReg .x15 (by decide)).trans ((huReg .x15 (by decide)).trans h.indexReg))
      ((hvReg .x18 (by decide)).trans huChoose) hvProd
  obtain ⟨n, y, hn', hxy, hyPc, hyTerm, hyReg, hyMem⟩ := signed_term x j _ hxPc hxTerm
  have hSigned : SignWotsCumulativeStep.termBits y = term w k sum j := by
    have hh : j * w ≤ sum := by omega
    rw [hyTerm, term, if_pos hh, show sum - j * w = b by omega]
  have hsyReg : RegsPreserved [.x8, .x9, .x18, .x19, .x29, .x30, .x31] s y :=
    ((huReg.trans hvReg (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x)).trans hxReg
      (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x)).trans hyReg
      (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x)
  obtain ⟨t, hyt, htPc, htAcc, htReg, htMem⟩ := SignWotsCumulativeStep.add y hyPc
  have hAcc : acc y = accumulate w k sum j := by
    unfold acc
    rw [hsyReg .x14 (by decide), hsyReg .x13 (by decide)]
    exact h.value
  have hPcEq : y.getReg .x16 = y.getReg .x15 ↔ j = k := by
    rw [hsyReg .x16 (by decide), hsyReg .x15 (by decide), h.kSaved, h.indexReg,
      eq_word _ _ (by omega) (by omega), eq_comm]
  exact ⟨44 + n, 65 + n, t, by omega, by omega, ((((hsu.trans huv).trans hvx).trans hxy).trans hyt).of_eq (by omega) (by omega),
    by simpa only [htPc, hPcEq], by rw [htAcc, hAcc, hSigned, accumulate],
    hsyReg.trans htReg (fun _ x => reg_mem_of_subset (by decide) x) (fun _ x => reg_mem_of_subset (by decide) x),
    (((htMem.trans hyMem).trans hxMem).trans hvMem).trans huMem⟩

private theorem next (s : MachineState) (w k sum b j : Nat) (hk : k ≤ 22) (hj : j ≤ k)
    (hn : sum + k ≤ 526) (hw : w ≤ 70) (hb : b ≤ 506) (hRem : b + j * w = sum)
    (hpc : s.pc = 0x35f4#64) (h : LoopAt s w k sum b j) (ht : TablesAt s) :
    ∃ n c t, n ≤ 53 ∧ c ≤ 74 ∧ Steps signImage s n c t ∧
      t.pc = (if j = k ∨ b < w then 0x36c8#64 else 0x35f4#64) ∧
      acc t = accumulate w k sum (j + 1) ∧ RegsPreserved loopClobbers s t ∧ t.mem = s.mem ∧
      (j < k → w ≤ b → LoopAt t w k sum (b - w) (j + 1)) := by
  obtain ⟨n, c, u, hn', hc, hsu, huPc, huAcc, huReg, huMem⟩ :=
    term_run s w k sum b j hk hj hn hRem hpc h ht
  by_cases he : j = k
  · rw [if_pos he] at huPc
    rw [if_pos (Or.inl he)]
    exact ⟨n, c, u, by omega, by omega, hsu, huPc, huAcc,
      huReg.mono (fun _ x => reg_mem_of_subset (by decide) x), huMem,
      fun hh _ => False.elim (by omega)⟩
  · rw [if_neg he] at huPc
    obtain ⟨m, t, hm, hut, htPc, htReg, htMem, htNext⟩ :=
      SignWotsCumulativeStep.advance u w b j (chooseAddress k j) hb hw huPc
        ((huReg .x10 (by decide)).trans h.wReg) ((huReg .x12 (by decide)).trans h.boundReg)
        ((huReg .x15 (by decide)).trans h.indexReg) ((huReg .x6 (by decide)).trans h.choose)
    have hRegs : RegsPreserved loopClobbers s t :=
      huReg.trans htReg (fun _ x => reg_mem_of_subset (by decide) x) (fun _ x => reg_mem_of_subset (by decide) x)
    have htAcc : acc t = accumulate w k sum (j + 1) := by
      unfold acc
      rw [htReg .x14 (by decide), htReg .x13 (by decide)]
      exact huAcc
    refine ⟨n + m, c + m, t, by omega, by omega, hsu.trans hut, by simpa only [he, false_or] using htPc,
      htAcc, hRegs, htMem.trans huMem, ?_⟩
    intro hjk hwb
    obtain ⟨htB, htJ, htChoose⟩ := htNext hwb
    refine ⟨(hRegs .x10 (by decide)).trans h.wReg, (hRegs .x11 (by decide)).trans h.kReg, htB,
      (hRegs .x16 (by decide)).trans h.kSaved, htJ, (hRegs .x5 (by decide)).trans h.valK, htAcc,
      ?_, (hRegs .x7 (by decide)).trans h.odds, (hRegs .x28 (by decide)).trans h.inverses,
      (hRegs .x17 (by decide)).trans h.valuations⟩
    rw [htChoose, chooseAddress, chooseAddress, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]
    congr 1

/-- Iterate the actual cumulative-count body until all possibly nonzero
    terms have been consumed. -/
theorem loop (s : MachineState) (w k sum b j fuel : Nat)
    (hk : k ≤ 22) (hj : j + fuel = k) (hn : sum + k ≤ 526) (hm : sum ≤ 506) (hw : w ≤ 70)
    (hRem : b + j * w = sum) (hpc : s.pc = 0x35f4#64) (h : LoopAt s w k sum b j) (ht : TablesAt s) :
    ∃ n c m t, n ≤ 53 * (fuel + 1) ∧ c ≤ 74 * (fuel + 1) ∧ Steps signImage s n c t ∧
      t.pc = 0x36c8#64 ∧ m ≤ k + 1 ∧ (k + 1 = m ∨ sum < m * w) ∧
      acc t = accumulate w k sum m ∧ RegsPreserved loopClobbers s t ∧ t.mem = s.mem := by
  induction fuel generalizing s b j with
  | zero =>
    have he : j = k := by omega
    obtain ⟨n, c, t, hN, hC, hst, htPc, htAcc, htReg, htMem, _⟩ :=
      next s w k sum b j hk (by omega) hn hw (by omega) hRem hpc h ht
    exact ⟨n, c, j + 1, t, by omega, by omega, hst, by rw [if_pos (Or.inl he)] at htPc; exact htPc,
      by omega, Or.inl (by omega), htAcc, htReg, htMem⟩
  | succ fuel ih =>
    obtain ⟨n, c, u, hN, hC, hsu, huPc, huAcc, huReg, huMem, huAt⟩ :=
      next s w k sum b j hk (by omega) hn hw (by omega) hRem hpc h ht
    by_cases hw' : b < w
    · rw [if_pos (Or.inr hw')] at huPc
      have hDone : sum < (j + 1) * w := by rw [Nat.add_mul, Nat.one_mul]; omega
      exact ⟨n, c, j + 1, u, by omega, by omega, hsu, huPc, by omega, Or.inr hDone, huAcc, huReg, huMem⟩
    · have hJ : j < k := by omega
      rw [if_neg (by omega)] at huPc
      have hRem' : b - w + (j + 1) * w = sum := by rw [Nat.add_mul, Nat.one_mul]; omega
      have huTable := tables_eq ht huMem
      obtain ⟨nu, cu, m, t, hNu, hCu, hut, htPc, hM, hDone, htAcc, htReg, htMem⟩ :=
        ih u (b - w) (j + 1) (by omega) hRem' huPc (huAt hJ (by omega)) huTable
      exact ⟨n + nu, c + cu, m, t, by omega, by omega, hsu.trans hut, htPc, hM, hDone, htAcc,
        huReg.trans htReg (fun _ x => x) (fun _ x => x), htMem.trans huMem⟩

abbrev gas : Nat := 1800

/-- The nonnegative cumulative-count call returns exactly the suffix count
    in a1:a0, with its stack and callee-saved registers restored. -/
theorem run (s : MachineState) (p : Word) (w k b bound : Nat)
    (hp : StackValid p) (hpLo : 0xd610 ≤ p.toNat) (hpHi : p.toNat + 32 ≤ 0xfffb80)
    (hW : 0 < w ∧ w ≤ 70) (hK : 1 ≤ k ∧ k ≤ 22) (hB : b ≤ bound ∧ b ≤ 506 ∧ b + k ≤ 526)
    (hpc : s.pc = sign_pc_cumulative) (hSp : s.getReg .x2 = p + 32#64)
    (hWReg : s.getReg .x10 = BitVec.ofNat 64 w) (hKReg : s.getReg .x11 = BitVec.ofNat 64 k)
    (hBReg : s.getReg .x12 = BitVec.ofNat 64 b) (hTable : TablesAt s) :
    ∃ n c t, n ≤ gas ∧ c ≤ gas ∧ Steps signImage s n c t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ resultBits t = BitVec.ofNat 128 (cumulative w bound k b) ∧
      RegsPreserved SignWotsUnrankLoop.cumulativeClobbers s t ∧ MemEqOutside (stackRange p) s t := by
  obtain ⟨u, hsu, huPc, huSp, huW, huK, huB, huSavedK, huJ, huV, huAcc, huChoose, huOdd, huInv,
    huVal, huSaved, huReg, huMem⟩ :=
    SignWotsCumulativeEnter.enter s p w b k hB.2.2 hK.2 hp hpLo hpHi hpc hSp hWReg hBReg hKReg hTable
  have huAt : LoopAt u w k b b 0 :=
    ⟨huW, huK, huB, huSavedK, huJ, huV, huAcc, huChoose, huOdd, huInv, huVal⟩
  have huTable := SignWotsCumulativeEnter.tables_kept hTable hpLo hpHi huMem
  obtain ⟨n, c, m, v, hN, hC, huv, hvPc, hm, hDone, hvAcc, hvReg, hvMem⟩ :=
    loop u w k b b 0 k hK.2 (by omega) hB.2.2 hB.2.1 hW.2 (by simp) huPc huAt huTable
  have hvSaved : SavedAt v s p := by simpa only [SavedAt, MachineState.getMem, hvMem] using huSaved
  have hvInv : wordAt v (invAddress k) (inverse k) := by
    simpa only [wordAt, MachineState.getMem, hvMem] using huTable.inv k (by omega)
  obtain ⟨t, hvt, htPc, htSp, htRes, htSave, htReg, htMem⟩ :=
    SignWotsCumulativeFrame.finish v s p k (accumulate w k b m) hp hK.2 hvPc
      ((hvReg .x2 (by decide)).trans huSp) ((hvReg .x16 (by decide)).trans huSavedK)
      hvAcc hvInv hvSaved
  have hFinished := finish_eq w bound k b m hW.1 hK.1 hB.1 hB.2.2 hm hDone
  refine ⟨24 + n + 18, 27 + c + 30, t, by unfold gas; omega, by unfold gas; omega,
    (hsu.trans huv).trans hvt, ?_, htRes.trans hFinished, ?_, ?_⟩
  · rw [htPc, hvReg .x1 (by decide), huReg .x1 (by decide)]
  · intro r hr
    by_cases hSave : r ∈ [.x2, .x8, .x9, .x18, .x19]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hSave
      rcases hSave with rfl | rfl | rfl | rfl | rfl
      · exact htSp.trans hSp.symm
      · exact htSave 3
      · exact htSave 2
      · exact htSave 1
      · exact htSave 0
    · rw [htReg r, hvReg r, huReg r] <;> simp [loopClobbers, termClobbers,
        SignWotsCumulativeEnter.enterClobbers, SignWotsUnrankLoop.cumulativeClobbers] at hSave hr ⊢ <;> tauto
  · simpa only [MemEqOutside, MachineState.getMem, htMem, hvMem] using huMem

/-- Supply the binary-search call specification from the exact entry and
    memory frame of the arithmetic subroutine. -/
theorem midpoint (origin : MachineState) (p : Word) (w k sum bound : Nat)
    (hp : StackValid p) (hpLo : 0xd610 ≤ p.toNat) (hpHi : p.toNat + 32 ≤ 0xfffb80)
    (hW : 0 < w ∧ w ≤ 70) (hK : 1 ≤ k ∧ k ≤ 22) (hB : sum ≤ bound ∧ sum ≤ 506 ∧ sum + k ≤ 526)
    (hSp : origin.getReg .x2 = p + 32#64) (hTable : TablesAt origin) :
    SignWotsUnrankLoop.Cumulative origin (stackRange p) gas w k sum (cumulative w bound k) := by
  intro s b hb hAt hSp' hMem
  obtain ⟨hpc, hRa, hWReg, hKReg, hBReg⟩ := hAt
  have hBound : b ≤ bound ∧ b ≤ 506 ∧ b + k ≤ 526 := ⟨by omega, by omega, by omega⟩
  obtain ⟨n, c, t, hn, hc, hst, htPc, htRes, htReg, htMem⟩ :=
    run s p w k b bound hp hpLo hpHi hW hK hBound hpc (hSp'.trans hSp) hWReg hKReg hBReg
      (SignWotsCumulativeEnter.tables_kept hTable hpLo hpHi hMem)
  exact ⟨n, c, t, hn, hc, hst, by rw [htPc, hRa]; rfl, htRes, htReg, htMem⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeRun
