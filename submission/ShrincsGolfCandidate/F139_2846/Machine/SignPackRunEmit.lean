import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunPush
import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunTailCodec

namespace ShrincsGolfCandidate.F139_2846.Machine.SignPackRunEmit

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunEntry (limbsBase)
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunFrame
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunPush (AccAt)
open ShrincsGolfCandidate.F139_2846.Machine.SignTailLimbs (value base)
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunTailBytes (source target size)
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunBitField (bitAddress)
open ShrincsGolfCandidate.F139_2846.WireLayout (TAIL_BYTES)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private abbrev word := BitVec.ofNat 64

private theorem limb_value (xs : List (BitVec 32)) (i : Nat) (hi : i < xs.length) :
    value xs / base ^ i % base = xs[i].toNat := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hx : x.toNat < base := x.isLt
    cases i with
    | zero =>
      simp only [pow_zero, Nat.div_one, value, List.getElem_cons_zero]
      change (x.toNat + 4294967296 * value xs) % 4294967296 = x.toNat
      omega
    | succ i =>
      have hd : (x.toNat + base * value xs) / base = value xs := by
        change (x.toNat + 4294967296 * value xs) / 4294967296 = _
        omega
      rw [show base ^ (i + 1) = base * base ^ i from pow_succ' _ _, ← Nat.div_div_eq_div_mul]
      change (x.toNat + base * value xs) / base / base ^ i % base = _
      rw [hd, List.getElem_cons_succ]
      exact ih i (by simpa using hi)

private theorem limb_bit (s : MachineState) (i : Nat) (hi : i < 1392) :
    (s.getByte (source (i / 8))).getLsbD (i % 8) =
      (s.getWord32 (word (0xfff4d0 + 4 * (i / 32)))).getLsbD (i % 32) := by
  unfold MachineState.getByte MachineState.getWord32
  have ha : alignToDword (source (i / 8)) = alignToDword (word (0xfff4d0 + 4 * (i / 32))) := by
    apply BitVec.eq_of_toNat_eq
    simp only [source, alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega : 0xfff4d0 + i / 8 < 2 ^ 64),
      bv_ofNat_toNat_of_lt (by omega : 0xfff4d0 + 4 * (i / 32) < 2 ^ 64)]
    omega
  rw [ha, extractByte_getLsbD]
  simp only [extractWord32, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, show i % 8 < 8 by omega, show i % 32 < 32 by omega,
    decide_true, Bool.true_and, byteOffset_eq, source,
    bv_ofNat_toNat_of_lt (by omega : 0xfff4d0 + i / 8 < 2 ^ 64),
    bv_ofNat_toNat_of_lt (by omega : 0xfff4d0 + 4 * (i / 32) < 2 ^ 64)]
  congr 1
  omega

theorem read_limbs (s : MachineState) (n : Nat) (ha : AccAt s n) (hn : n < 2 ^ (8 * TAIL_BYTES)) :
    readBuffer s 0xfff4d0 TAIL_BYTES = BitVec.ofNat (8 * TAIL_BYTES) n := by
  obtain ⟨xs, hl, hxs, hv⟩ := ha.exists_limbs
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change i < 1392 at hi
  let j : Fin xs.length := ⟨i / 32, by omega⟩
  have he : (BitVec.ofNat (8 * TAIL_BYTES) n).extractLsb' (32 * j.val) 32 = xs[j.val] := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
      Nat.shiftRight_eq_div_pow, pow_mul, ← hv]
    exact limb_value xs j.val j.isLt
  rw [readBuffer_getLsbD _ _ _ _ hi]
  change (s.getByte (source (i / 8))).getLsbD (i % 8) = _
  rw [limb_bit s i hi]
  have hx := hxs j
  change s.getWord32 (word (0xfff4d0 + 4 * (i / 32))) = xs[j.val] at hx
  rw [hx, ← he, BitVec.getLsbD_extractLsb']
  simp only [show i % 32 < 32 by omega, decide_true, Bool.true_and,
    show 32 * j.val + i % 32 = i by dsimp [j]; omega]

open private clearFrame from ShrincsGolfCandidate.F139_2846.Machine.SignPackRunBitField in
private theorem clear_exact (s : MachineState) :
    ByteFrame [(2675, 2692)] s (SignPackRunBitField.clear.res.toState s) := by
  intro a ha
  have hw := ha (2675, 2692) (by simp)
  by_cases he : a.toNat < 2672 ∨ 2696 ≤ a.toNat
  · exact (clearFrame s).getByte (by simp) _ (by simpa using he)
  · have hb : (2672 ≤ a.toNat ∧ a.toNat < 2675) ∨ (2692 ≤ a.toNat ∧ a.toNat < 2696) := by
      change a.toNat < 2675 ∨ 2692 ≤ a.toNat at hw
      omega
    have hc : a.toNat = 2672 ∨ a.toNat = 2673 ∨ a.toNat = 2674 ∨ a.toNat = 2692 ∨
        a.toNat = 2693 ∨ a.toNat = 2694 ∨ a.toNat = 2695 := by omega
    have heq : a = word a.toNat := by simp
    rw [heq]
    rcases hc with h | h | h | h | h | h | h <;> rw [h] <;>
      simp (config := {decide := true}) [MachineState.getByte, SignPackRunBitField.clear.res,
        memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge, alignToDword, byteOffset,
        extractByte_replaceByte_ne] <;> rfl

/-- Emit the encoded tail and clear the chain-flag bytes, preserving all other bytes. -/
theorem run (s : MachineState) (n : Nat) (hp : s.pc = 0x288c#64)
    (hsp : s.getReg .x2 = limbsBase) (h9 : s.getReg .x9 = 0x2cc8#64)
    (ha : AccAt s n) (hn : n < 2 ^ (8 * TAIL_BYTES)) :
    ∃ t, Steps signImage s 1991 1991 t ∧ t.pc = 0x28ec#64 ∧
      t.getReg .x2 = limbsBase ∧ t.getReg .x9 = 0x2cc8#64 ∧ t.getReg .x10 = 0#64 ∧
      readBuffer t 2752 TAIL_BYTES = BitVec.ofNat (8 * TAIL_BYTES) n ∧
      (∀ j : Fin 17, t.getByte (bitAddress j.val) = 0#8) ∧
      ByteFrame [(2675, 2692), (2752, 2926)] s t := by
  obtain ⟨u, hs, hu, hbytes, hf, hregs⟩ := SignPackRunTailBytes.emit_framed s hp hsp
  let t := SignPackRunBitField.clear.res.toState u
  obtain ⟨ht, hp', hz, hg, _⟩ := SignPackRunBitField.clear_bytes u hu
  have hclear := clear_exact u
  refine ⟨t, hs.trans ht, hp', (hg _ (by decide)).trans ((hregs _ (by decide)).trans hsp),
    (hg _ (by decide)).trans ((hregs _ (by decide)).trans h9), rfl, ?_, hz, ?_⟩
  · apply Eq.trans (SignPackRunTailCodec.read_tail s t _) (read_limbs s n ha hn)
    intro i hi
    rw [hclear _ ?_, hbytes i hi]
    intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    right
    change i < 174 at hi
    change 2692 ≤ (word (2752 + i)).toNat
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  · intro a ha'
    rw [hclear a (fun r hr => ha' r (by simp [List.mem_singleton.mp hr])), hf a]
    intro i hi he
    have hn' := ha' (2752, 2926) (by simp)
    rw [he] at hn'
    change i < 174 at hi
    change (word (2752 + i)).toNat < 2752 ∨ 2926 ≤ (word (2752 + i)).toNat at hn'
    rw [bv_ofNat_toNat_of_lt (by omega)] at hn'
    omega

end ShrincsGolfCandidate.F139_2846.Machine.SignPackRunEmit
