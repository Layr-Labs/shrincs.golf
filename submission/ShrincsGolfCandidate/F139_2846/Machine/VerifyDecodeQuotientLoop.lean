import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeQuotientStep

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeQuotientLoop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.TailLimbs
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeTables
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeCodec (tail cap quotient)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeQuotientStep (divisor)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyInputs (Loaded)

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

abbrev Pass (raw : Bytes SIG_BYTES) : Prop := ∀ j, quotient raw j < cap j

def Stored (s : MachineState) (raw : Bytes SIG_BYTES) (i : Nat) : Prop :=
  ∀ j : Fin 5, j.val < i →
    s.getMem (WireSlots.quotientAddr j) = (BitVec.ofNat 128 (quotient raw j)).extractLsb' 0 64 ∧
    s.getMem (WireSlots.quotientAddr j + 8#64) = (BitVec.ofNat 128 (quotient raw j)).extractLsb' 64 64

abbrev ranges : List (Nat × Nat) := VerifyDecodePop.ranges ++ [(0x2f20, 0x2f70)]

private theorem word_frame {s t : MachineState} (i j : Fin 5) (hne : j ≠ i)
    (h : MemEqOutside (VerifyDecodeQuotientStep.ranges i) s t) :
    t.getMem (WireSlots.quotientAddr j) = s.getMem (WireSlots.quotientAddr j) ∧
    t.getMem (WireSlots.quotientAddr j + 8#64) = s.getMem (WireSlots.quotientAddr j + 8#64) := by
  constructor <;> apply h <;> fin_cases i <;> fin_cases j <;> first | decide | exact (hne rfl).elim

private theorem broadFrame {s t : MachineState} (i : Fin 5)
    (h : MemEqOutside (VerifyDecodeQuotientStep.ranges i) s t) : MemEqOutside ranges s t := by
  apply h.mono
  intro a ha r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact ha r (List.mem_append.mpr (.inl hr))
  · have he := List.mem_singleton.mp hr
    subst r
    have hh := ha (0x2f20, 0x2f70) (by decide)
    have hb : 0x2f20 ≤ (WireSlots.quotientAddr i).toNat ∧
        (WireSlots.quotientAddr i).toNat + 16 ≤ 0x2f70 := by fin_cases i <;> decide
    omega

/-- Run the remaining quotient checks and retain each checked quotient. -/
theorem loop (s : MachineState) (words : List (BitVec 32)) (i k : Nat) (hend : i + k = 5)
    (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES)
    (hs : VerifyDecodeQuotientCall.At s i) (hw : VerifyDecodePop.At s words)
    (hsize : words.length ≤ 6) (hne : words ≠ []) (hnorm : VerifyTailValue.Normalized words)
    (hval : limbValue words = tail raw / divisor i) (hl : Loaded s msg pk raw)
    (hprev : ∀ j : Fin 5, j.val < i → quotient raw j < cap j)
    (hstore : Stored s raw i) :
    ∃ steps cycles t, steps ≤ cycles ∧ cycles ≤ 218 * k + 2 ∧ Steps verifyImage s steps cycles t ∧
      MemEqOutside ranges s t ∧ t.getReg .x2 = stack ∧
      t.getReg .x8 = s.getReg .x8 ∧ t.getReg .x9 = s.getReg .x9 ∧
      t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = 8589934584#64 ∧
      (if Pass raw then t.pc = 0x1690#64 ∧ Stored t raw 5 ∧
        ∃ quot, VerifyDecodePop.At t quot ∧ quot.length ≤ 6 ∧ quot ≠ [] ∧
          VerifyTailValue.Normalized quot ∧ limbValue quot = tail raw / divisor 5
      else t.pc = 0x1a24#64 ∧ t.getReg .x10 = 0#64) := by
  induction k generalizing s i words with
  | zero =>
    have he : i = 5 := by omega
    subst i
    have hp : Pass raw := fun j => hprev j j.isLt
    obtain ⟨t, hst, htPc, htMem, htReg⟩ := VerifyDecodeQuotientCall.done s hs
    have hf : MemEqOutside ranges s t := fun a _ => congrFun htMem a
    have htWords : VerifyDecodePop.At t words := by
      refine ⟨(htReg .x2 (by decide)).trans hw.stackReg, hw.size, ?_, ?_⟩
      · simpa only [MachineState.getWord32, MachineState.getMem, htMem] using hw.countWord
      · intro j
        simpa only [MachineState.getWord32, MachineState.getMem, htMem] using hw.wordsAt j
    refine ⟨2, 2, t, le_rfl, le_rfl, hst, hf, htWords.stackReg, htReg .x8 (by decide),
      htReg .x9 (by decide), htReg .x18 (by decide), (htReg .x19 (by decide)).trans hs.maskHi, ?_⟩
    rw [if_pos hp]
    exact ⟨htPc, fun j hj => by simpa only [MachineState.getMem, htMem] using hstore j hj,
      words, htWords, hsize, hne, hnorm, hval⟩
  | succ k ih =>
    let j : Fin 5 := ⟨i, by omega⟩
    obtain ⟨a, b, u, quot, hab, hb, hsu, huPc, hu0, huNext, huWords, huNe, huNorm, huVal, huLen,
      huLo, huHi, huFrame, hu8, hu9, hu18, hu19⟩ := VerifyDecodeQuotientStep.one s words j msg pk raw hs hw hval hl
    have hf := broadFrame j huFrame
    by_cases h : quotient raw j < cap j
    · have hstore' : Stored u raw (i + 1) := by
        intro z hz
        by_cases he : z = j
        · subst z
          exact ⟨huLo, huHi⟩
        · have hz' : z.val < i := by
            have hv : z.val ≠ i := fun hv => he (Fin.ext hv)
            omega
          obtain ⟨h0, h1⟩ := word_frame j z he huFrame
          exact ⟨h0.trans (hstore z hz').1, h1.trans (hstore z hz').2⟩
      have hp' (z : Fin 5) (hz : z.val < i + 1) : quotient raw z < cap z := by
        by_cases hz' : z.val < i
        · exact hprev z hz'
        · have he : z = j := Fin.ext (show z.val = i by omega)
          exact he ▸ h
      obtain ⟨a', b', t, hab', hb', hut, hft, htSp, ht8, ht9, ht18, ht19, ht⟩ :=
        ih u quot (i + 1) (by omega) (huNext h) huWords (huLen.trans hsize) (huNe hne) huNorm huVal
          (hl.of_frame hf (by decide) (by decide) (by decide)) hp' hstore'
      exact ⟨a + a', b + b', t, by omega, by omega, hsu.trans hut, hf.trans hft, htSp,
        ht8.trans hu8, ht9.trans hu9, ht18.trans hu18, ht19, ht⟩
    · have hp : ¬Pass raw := fun hh => h (hh j)
      refine ⟨a, b, u, hab, by omega, hsu, hf, huWords.stackReg, hu8, hu9, hu18, hu19, ?_⟩
      rw [if_neg hp]
      exact ⟨huPc.trans (if_neg h), hu0.trans (if_neg h)⟩

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeQuotientLoop
