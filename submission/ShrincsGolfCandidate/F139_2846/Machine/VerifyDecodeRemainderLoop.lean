import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeRemainder
import ShrincsGolfCandidate.F139_2846.Machine.VerifyInputs

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeRemainderLoop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.TailLimbs
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeRemainder (At ranges)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyTailRadix
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeCodec (tail rank remainder)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyInputs (Loaded)

set_option maxRecDepth 8000

def divisor (i : Nat) : Nat := (popRadices.take (50 + i)).prod

private theorem next_divisor (i : Fin 4) : divisor (i.val + 1) = divisor i.val * Simplex.step i := by
  fin_cases i <;> decide

private theorem next_digit (raw : Bytes SIG_BYTES) (i : Fin 4) :
    tail raw / divisor i.val % Simplex.step i = remainder raw i := by
  unfold divisor remainder popDigit
  congr 1
  fin_cases i <;> rfl

theorem remainder_lt (raw : Bytes SIG_BYTES) (i : Fin 4) : remainder raw i < Simplex.step i := by
  rw [← next_digit]
  exact Nat.mod_lt _ (Simplex.step_pos i)

def Stored (s : MachineState) (raw : Bytes SIG_BYTES) (i : Nat) : Prop :=
  ∀ j : Fin 4, j.val < i → s.getWord32 (WireSlots.counterAddr j) = BitVec.ofNat 32 (remainder raw j)

/-- Pop the four counter remainders and expose the normalized simplex rank. -/
theorem loop (s : MachineState) (words : List (BitVec 32)) (i k : Nat) (hend : i + k = 4)
    (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) (hs : At s i) (hw : VerifyDecodePop.At s words)
    (hsize : words.length ≤ 6) (hne : words ≠ []) (hnorm : VerifyTailValue.Normalized words)
    (hval : limbValue words = tail raw / divisor i) (hl : Loaded s msg pk raw)
    (hstore : Stored s raw i) :
    ∃ steps cycles t quot, steps ≤ cycles ∧ cycles ≤ 185 * k ∧ Steps verifyImage s steps cycles t ∧
      t.pc = 0x16d0#64 ∧ VerifyDecodePop.At t quot ∧ quot.length ≤ 6 ∧ quot ≠ [] ∧
      VerifyTailValue.Normalized quot ∧ limbValue quot = rank raw ∧ Stored t raw 4 ∧
      MemEqOutside ranges s t ∧ t.getReg .x8 = s.getReg .x8 ∧ t.getReg .x9 = s.getReg .x9 ∧
      t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = s.getReg .x19 := by
  induction k generalizing s i words with
  | zero =>
    have he : i = 4 := by omega
    subst i
    exact ⟨0, 0, s, words, le_rfl, le_rfl, Steps.refl s, hs.pc, hw, hsize, hne, hnorm, hval, hstore,
      MemEqOutside.refl _ s, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    let j : Fin 4 := ⟨i, by omega⟩
    obtain ⟨a, b, u, quot, hab, hb, hsu, huNext, huWords, huNe, huNorm, huVal, huLen, huStore,
      huPrior, huFrame, hu8, hu9, hu18, hu19⟩ := VerifyDecodeRemainder.one s words j hs hw hl.data
    have huData := hl.of_frame huFrame (by decide) (by decide) (by decide)
    have hstore' : Stored u raw (i + 1) := by
      intro z hz
      by_cases he : z = j
      · subst z
        rw [huStore, hval, next_digit raw j]
      · have hz' : z.val < i := by
          have hv : z.val ≠ i := fun hv => he (Fin.ext hv)
          omega
        exact (huPrior z he).trans (hstore z hz')
    have huVal' : limbValue quot = tail raw / divisor (i + 1) := by
      rw [huVal, hval, Nat.div_div_eq_div_mul, next_divisor j]
    obtain ⟨a', b', t, last, hab', hb', hut, htPc, htWords, htSize, htNe, htNorm, htVal,
      htStore, htFrame, ht8, ht9, ht18, ht19⟩ :=
      ih u quot (i + 1) (by omega) huNext huWords (huLen.trans hsize) (huNe hne) huNorm huVal' huData hstore'
    exact ⟨a + a', b + b', t, last, by omega, by omega, hsu.trans hut, htPc, htWords, htSize,
      htNe, htNorm, htVal, htStore, huFrame.trans htFrame, ht8.trans hu8, ht9.trans hu9,
      ht18.trans hu18, ht19.trans hu19⟩

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeRemainderLoop
