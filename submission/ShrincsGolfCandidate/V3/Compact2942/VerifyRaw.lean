import ShrincsGolfCandidate.V3.Compact2942.VerifyMixed
import ShrincsGolfCandidate.V3.Compact2942.Wire
namespace ShrincsGolfCandidate.V3.Compact2942.VerifyRaw
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv VerifyMixed
open VerifyBars (W)
set_option maxRecDepth 12000
set_option maxHeartbeats 900000

structure RawRegs (s : MachineState) (c : Counters.Raw) : Prop where
  c0 : s.getReg .x20 = W c.c0
  c1 : s.getReg .x21 = W c.c1
  c2 : s.getReg .x22 = W c.c2
  c3 : s.getReg .x23 = W c.c3

structure LowBits (z w : Word) (p : Counters.Packed) : Prop where
  l0 : ((z <<< 19) >>> 53) = W p.l0.toNat
  l1 : ((z <<< 8) >>> 53) = W p.l1.toNat
  l2 : (z >>> 56) ||| ((w <<< 61) >>> 53) = W p.l2.toNat
  l3 : (w <<< 50) >>> 53 = W p.l3.toNat

private theorem group2 (m h k l : Nat) (small : l < 2 ^ 11) :
    ((((W m + W h * W k) <<< 11) ||| W l) <<< 2) = W (4 * l + 8192 * (m + k * h)) := by
  rw [BitVec.ofNat_mul_ofNat, BitVec.ofNat_add_ofNat, BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow]
  change (W (m + h * k) * W 2048 ||| W l) * W 4 = _
  rw [BitVec.ofNat_mul_ofNat, ← BitVec.ofNat_or, Nat.mul_comm (m + h * k) 2048,
    ← Nat.two_pow_add_eq_or_of_lt small (m + h * k)]
  rw [BitVec.ofNat_mul_ofNat]
  congr 1
  have : h * k = k * h := Nat.mul_comm h k
  omega

private theorem group3 (m h k l : Nat) (small : l < 2 ^ 11) :
    ((((W m + W h * W k) <<< 11) ||| W l) <<< 3) = W (8 * l + 16384 * (m + k * h)) := by
  rw [BitVec.ofNat_mul_ofNat, BitVec.ofNat_add_ofNat, BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow]
  change (W (m + h * k) * W 2048 ||| W l) * W 8 = _
  rw [BitVec.ofNat_mul_ofNat, ← BitVec.ofNat_or, Nat.mul_comm (m + h * k) 2048,
    ← Nat.two_pow_add_eq_or_of_lt small (m + h * k)]
  rw [BitVec.ofNat_mul_ofNat]
  congr 1
  have : h * k = k * h := Nat.mul_comm h k
  omega

private theorem gap (a b : Nat) : (W (a + b + 1) - W a) + 0xffffffffffffffff#64 = W b := by
  have eq : W (a + b + 1) = (W b + W 1) + W a := by
    simp only [W, BitVec.ofNat_add_ofNat]
    exact congrArg (BitVec.ofNat 64) (by omega)
  rw [eq, BitVec.add_sub_cancel]
  rw [show 0xffffffffffffffff#64 = -(W 1) by decide, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]

private def overflow (a b c d : Word) : Word := (((a ||| b) ||| c) >>> 23) ||| (d >>> 22)
private theorem pc_of (s : MachineState) : let t := VerifyBlocks.raw.res.toState s
    t.pc = if overflow (t.getReg .x20) (t.getReg .x21) (t.getReg .x22) (t.getReg .x23) != 0 then 0x2314 else 0x210c := rfl
private theorem zero_of (v : Nat) (hv : v < 2 ^ 64) (k : Nat) : (W v >>> k) = 0#64 ↔ v < 2 ^ k := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.shiftRight_eq_div_pow]
  change v / 2 ^ k = 0 ↔ v < 2 ^ k
  exact Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)
private theorem bounded (p : Counters.Packed) (good : Counters.valid p) :
    let v := Counters.decode p
    v.c0 < 2 ^ 64 ∧ v.c1 < 2 ^ 64 ∧ v.c2 < 2 ^ 64 ∧ v.c3 < 2 ^ 64 := by
  have h := (Colex.decode_spec _ good).1
  simp only [Colex.Fits, Colex.bars, List.sum_cons, List.sum_nil] at h
  have a := p.l0.isLt; have b := p.l1.isLt; have c := p.l2.isLt; have d := p.l3.isLt
  simp only [Counters.decode]
  omega

private theorem range_aux (v : Counters.Raw) (a : v.c0 < 2 ^ 64) (b : v.c1 < 2 ^ 64) (c : v.c2 < 2 ^ 64) (d : v.c3 < 2 ^ 64) :
    overflow (W v.c0) (W v.c1) (W v.c2) (W v.c3) = 0#64 ↔ Wire.inRange v := by
  simp only [overflow, BitVec.ushiftRight_or_distrib, BitVec.or_eq_zero_iff]
  rw [zero_of v.c0 a 23, zero_of v.c1 b 23, zero_of v.c2 c 23, zero_of v.c3 d 22]
  change ((_ ∧ _) ∧ _) ∧ _ ↔ _ ∧ _ ∧ _ ∧ _
  tauto

private theorem range_iff (p : Counters.Packed) (good : Counters.valid p) : let v := Counters.decode p
    overflow (W v.c0) (W v.c1) (W v.c2) (W v.c3) = 0#64 ↔ Wire.inRange v := by
  obtain ⟨a, b, c, d⟩ := bounded p good
  exact range_aux _ a b c d

theorem decode (s : MachineState) (p : Counters.Packed) (good : Counters.valid p)
    (x y z w : Word) (words : Words s x y z w) (mid : MidRegs s p.mixed.toNat) (low : LowBits z w p)
    (bars : let v := VerifyGridRoute.values (Colex.decode (p.mixed.toNat / 2920300))
            s.getReg .x26 = W v.d ∧ s.getReg .x25 = W v.c ∧ s.getReg .x24 = W v.b ∧ s.getReg .x27 = W v.a) :
    let t := VerifyBlocks.raw.res.toState s
    t.pc = (if Wire.inRange (Counters.decode p) then 0x210c else 0x2314) ∧
      RawRegs t (Counters.decode p) ∧ Words t x y z w ∧
      (∀ addr, t.getMem addr = s.getMem addr) ∧ Saves s t := by
  intro t
  let h := Colex.decode (p.mixed.toNat / 2920300)
  obtain ⟨bd, bc, bb, ba⟩ := bars
  change s.getReg .x26 = W (h.h0 + h.h1 + h.h2 + h.h3 + 3) at bd
  change s.getReg .x25 = W (h.h0 + h.h1 + h.h2 + 2) at bc
  change s.getReg .x24 = W (h.h0 + h.h1 + 1) at bb
  change s.getReg .x27 = W h.h0 at ba
  have b1 : ((s.getReg .x24 - s.getReg .x27) + 0xffffffffffffffff#64) = W h.h1 := by rw [bb, ba, gap]
  have b2 : ((s.getReg .x25 - s.getReg .x24) + 0xffffffffffffffff#64) = W h.h2 := by
    rw [bb, bc, show h.h0 + h.h1 + h.h2 + 2 = h.h0 + h.h1 + 1 + h.h2 + 1 by omega, gap]
  have b3 : ((s.getReg .x26 - s.getReg .x25) + 0xffffffffffffffff#64) = W h.h3 := by
    rw [bc, bd, show h.h0 + h.h1 + h.h2 + h.h3 + 3 = h.h0 + h.h1 + h.h2 + 2 + h.h3 + 1 by omega, gap]
  have regs : RawRegs t (Counters.decode p) := by
    constructor
    · change (((s.getReg .x20 + s.getReg .x27 * W 50) <<< 11 ||| ((s.getReg .x18 <<< 19) >>> 53)) <<< 2) = _
      rw [mid.m0, ba, words.w2, low.l0]; exact group2 _ _ _ _ p.l0.isLt
    · change (((s.getReg .x21 + ((s.getReg .x24 - s.getReg .x27) + 0xffffffffffffffff#64) * W 53) <<< 11 ||| ((s.getReg .x18 <<< 8) >>> 53)) <<< 2) = _
      rw [mid.m1, b1, words.w2, low.l1]; exact group2 _ _ _ _ p.l1.isLt
    · change (((s.getReg .x22 + ((s.getReg .x25 - s.getReg .x24) + 0xffffffffffffffff#64) * W 58) <<< 11 ||| ((s.getReg .x18 >>> 56) ||| ((s.getReg .x19 <<< 61) >>> 53))) <<< 2) = _
      rw [mid.m2, b2, words.w2, words.w3, low.l2]; exact group2 _ _ _ _ p.l2.isLt
    · change (((s.getReg .x23 + ((s.getReg .x26 - s.getReg .x25) + 0xffffffffffffffff#64) * W 19) <<< 11 ||| ((s.getReg .x19 <<< 50) >>> 53)) <<< 3) = _
      rw [mid.m3, b3, words.w3, low.l3]; exact group3 _ _ _ _ p.l3.isLt
  refine ⟨?_, regs, ⟨words.w0, words.w1, words.w2, words.w3⟩, fun _ => rfl, ?_⟩
  · have e := pc_of s
    change t.pc = _ at e
    rw [regs.c0, regs.c1, regs.c2, regs.c3] at e
    rw [e]
    by_cases r : Wire.inRange (Counters.decode p)
    · simp [(range_iff _ good).mpr r, r]
    · have non : overflow _ _ _ _ ≠ 0#64 := fun eq => r ((range_iff _ good).mp eq)
      simp [non, r]
  · intro r hr
    simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
end ShrincsGolfCandidate.V3.Compact2942.VerifyRaw
