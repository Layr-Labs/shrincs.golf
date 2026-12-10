import ShrincsGolfCandidate.M167_2832.Codec
import ShrincsGolfCandidate.M167_2832.Machine.Base
import ShrincsGolfCandidate.M167_2832.Machine.LeafByteSpecs
import ShrincsGolfCandidate.M167_2832.Machine.MemPreds
import ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
import ShrincsGolfCandidate.M167_2832.Machine.SgMilli
import ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
import ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
import ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
import ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase

/-!
# `M167_2832` Pack-Signature Common Definitions & Bit Lemmas (`SgPackSigCommon.lean`)
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgPackSigCommon

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.LeafByteSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Code Bundle & Memory Predicates -/

/-- Input memory invariant before `pack_sig`: all fields of `p : ParsedSig` live in scratch memory. -/
def ParsedSigInMem (s : MachineState) (p : ParsedSig) : Prop :=
  s.getMem ADDR_R97 = BitVec.ofNat 64 (p.r.toNat % 2 ^ 64) ∧
  s.getMem (ADDR_R97 + 8#64) = BitVec.ofNat 64 (p.r.toNat / 2 ^ 64) ∧
  (∀ l : Fin 4, s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (p.rHt l)) ∧
  (∀ c : Fin N_CARRY_TOTAL,
    s.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * c.val)) = BitVec.ofNat 64 (p.carryRem c % 2 ^ 64) ∧
    s.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * c.val) + 8#64) = BitVec.ofNat 64 (p.carryRem c / 2 ^ 64)) ∧
  (∀ i : Fin N_CHAIN_LIKE, NodeAt s (ADDR_NARR + BitVec.ofNat 64 (32 * i.val)) (p.chainLike i)) ∧
  (∀ j : Fin N_MERKLE_UNCARRY, NodeAt s (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN_LIKE + j.val))) (p.merkle j))

/-- Output byte invariant: first `n` bytes of the signature buffer at `0x50` equal `encodeSig p`. -/
def SigBytesAt (s : MachineState) (p : ParsedSig) (n : Nat) : Prop :=
  ∀ k < n, s.getByte (0x50#64 + BitVec.ofNat 64 k) = (encodeSig p).extractLsb' (8 * k) 8

/-- `ADDR_SMALL_LIMBS[0..43]` holds 44 32-bit limbs `ls`. -/
def LimbsAt (s : MachineState) (ls : List Nat) : Prop :=
  ls.length = 44 ∧ FracCodec.LimbsOK ls ∧
  ∀ i < 44, s.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (ls.getD i 0)

/-- `ADDR_SMALL_DIGS[0..180]` holds `smallDigitsOf p`. -/
def SmallDigsAt (s : MachineState) (p : ParsedSig) : Prop :=
  ∀ k < SMALL_DIGITS, s.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * k)) =
    BitVec.ofNat 64 ((smallDigitsOf p).getD k 0)

theorem ParsedSigInMem.of_memEqOutside {s t : MachineState} {p : ParsedSig} {rs : List (Nat × Nat)}
    (h : ParsedSigInMem s p) (hm : MemEqOutside rs s t)
    (hr97 : ∀ r ∈ rs, 0x1070 ≤ r.1 ∨ r.2 ≤ 0x1060)
    (hctr : ∀ r ∈ rs, 0x1090 ≤ r.1 ∨ r.2 ≤ 0x1070)
    (hcar : ∀ r ∈ rs, 0x10e0 ≤ r.1 ∨ r.2 ≤ 0x1090)
    (hnar : ∀ r ∈ rs, 0x3540 ≤ r.1 ∨ r.2 ≤ 0x2000) :
    ParsedSigInMem t p := by
  refine ⟨(hm _ fun r hr => by rcases hr97 r hr with h1 | h2 <;> simp [ADDR_R97] <;> omega).trans h.1,
    (hm _ fun r hr => by rcases hr97 r hr with h1 | h2 <;> simp [ADDR_R97] <;> omega).trans h.2.1,
    fun l => (hm _ fun r hr => by
      have hl := l.isLt; rcases hctr r hr with h1 | h2 <;>
        (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CTRS]; omega)).trans (h.2.2.1 l),
    fun c => ?_, fun i => ?_, fun j => ?_⟩
  · have hc : c.val < 5 := c.isLt
    exact ⟨(hm _ fun r hr => by rcases hcar r hr with h1 | h2 <;>
        (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CARRY_REM]; omega)).trans (h.2.2.2.1 c).1,
      (hm _ fun r hr => by rcases hcar r hr with h1 | h2 <;>
        (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CARRY_REM]; omega)).trans (h.2.2.2.1 c).2⟩
  · have hi : i.val < 133 := i.isLt
    exact (h.2.2.2.2.1 i).of_memEqOutside hm
      (fun r hr => by rcases hnar r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega))
      (fun r hr => by rcases hnar r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega))
      (fun r hr => by rcases hnar r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega))
  · have hj : j.val < 37 := j.isLt
    exact (h.2.2.2.2.2 j).of_memEqOutside hm
      (fun r hr => by rcases hnar r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR, N_CHAIN_LIKE]; omega))
      (fun r hr => by rcases hnar r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR, N_CHAIN_LIKE]; omega))
      (fun r hr => by rcases hnar r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR, N_CHAIN_LIKE]; omega))

theorem SigBytesAt.of_memEqOutside {s t : MachineState} {p : ParsedSig} {n : Nat} {rs : List (Nat × Nat)}
    (hn : n ≤ 2803) (h : SigBytesAt s p n) (hm : MemEqOutside rs s t)
    (hdisj : ∀ r ∈ rs, 0xb60 ≤ r.1 ∨ r.2 ≤ 0x50) : SigBytesAt t p n := by
  intro k hk
  unfold MachineState.getByte
  have hka : (0x50#64 + BitVec.ofNat 64 k).toNat = 0x50 + k := by
    rw [BitVec.toNat_add, show (0x50#64 : Word).toNat = 0x50 from rfl,
      bv_ofNat_toNat_of_lt (by omega)]; omega
  have hal : (alignToDword (0x50#64 + BitVec.ofNat 64 k)).toNat = ((0x50 + k) / 8) * 8 := by
    rw [alignToDword_toNat, hka]; omega
  rw [hm _ (fun r hr => by rcases hdisj r hr with h1 | h2 <;> (rw [hal]; omega))]
  exact h k hk

theorem SmallDigsAt.of_memEqOutside {s t : MachineState} {p : ParsedSig} {rs : List (Nat × Nat)}
    (h : SmallDigsAt s p) (hm : MemEqOutside rs s t)
    (hdisj : ∀ r ∈ rs, 0x1fb0 ≤ r.1 ∨ r.2 ≤ 0x1a00) : SmallDigsAt t p := by
  intro k hk
  unfold SMALL_DIGITS at hk
  rw [hm _ (fun r hr => by rcases hdisj r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega))]
  exact h k hk

theorem ps_carryRem_lt {p : ParsedSig} (hp : Encodable p) (c : Nat) (hc : c < 5) :
    p.carryRem ⟨c, hc⟩ < 2 ^ 128 := by
  rcases c with _ | _ | _ | _ | _ | k
  · have h := hp.2.1; change p.authTopRem < _; unfold AUTH_TOP_HI_RADIX at h; omega
  · have h := hp.2.2.1 0; change p.auth0Rem 0 < 83 * 2 ^ 104 at h; change p.auth0Rem 0 < _; omega
  · have h := hp.2.2.1 1; change p.auth0Rem 1 < 83 * 2 ^ 104 at h; change p.auth0Rem 1 < _; omega
  · have h := hp.2.2.1 2; change p.auth0Rem 2 < 81 * 2 ^ 104 at h; change p.auth0Rem 2 < _; omega
  · have h := hp.2.2.1 3; change p.auth0Rem 3 < 166 * 2 ^ 104 at h; change p.auth0Rem 3 < _; omega
  · omega

/-! ### Bit-Level Helpers for `encodeSig` & `smallDigitsOf` -/

theorem bv_slli32_srli32 (x : Word) :
    (x <<< (32 : Nat)) >>> (32 : Nat) = BitVec.ofNat 64 (x.toNat % 2 ^ 32) := by
  have hx := x.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 2 ^ 32)) (by decide))]
  omega

theorem bv_srli_toNat (x : Word) (sh : Nat) :
    x >>> sh = BitVec.ofNat 64 (x.toNat / 2 ^ sh) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by
    have := x.isLt; exact lt_of_le_of_lt (Nat.div_le_self _ _) this)]

theorem node_hiDig_chain (nd : Node) :
    (nodeLo1 nd >>> (57 : Nat)) ||| (BitVec.ofNat 64 (nodeHiBit nd) <<< (7 : Nat)) =
      BitVec.ofNat 64 (nd.toNat / 2 ^ 121) := by
  have hlt : nd.toNat < 2 ^ 129 := nd.isLt
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, nodeLo1, BitVec.getLsbD_extractLsb']
  have hrhs : (BitVec.ofNat 64 (nd.toNat / 2 ^ 121)).getLsbD k = nd.toNat.testBit (121 + k) := by
    rw [← BitVec.testBit_toNat, bv_ofNat_toNat_of_lt (by omega : nd.toNat / 2 ^ 121 < 2 ^ 64),
      Nat.testBit_div_two_pow, Nat.add_comm]
  rw [hrhs]
  by_cases hk7 : k < 7
  · simp only [show 57 + k < 64 by omega, decide_true, Bool.true_and, hk7, Bool.not_true,
      Bool.and_false, Bool.false_and, Bool.or_false]
    rw [← BitVec.testBit_toNat, show 64 + (57 + k) = 121 + k by omega]
  · by_cases hk8 : k = 7
    · subst hk8
      simp only [show ¬ (57 + 7 < 64) by decide, decide_false, Bool.false_and, Bool.false_or,
        show (7 : Nat) < 64 by decide, decide_true, Bool.true_and, show ¬ ((7 : Nat) < 7) by decide,
        Bool.not_false, Nat.sub_self, nodeHiBit, show 121 + 7 = 128 from rfl]
      rw [← BitVec.testBit_toNat (x := nd) (i := 128)]
      cases nd.toNat.testBit 128 <;> rfl
    · have h1 : ¬ (57 + k < 64) := by omega
      have h2 : ¬ (k < 7) := by omega
      have h3 : (BitVec.ofNat 64 (nodeHiBit nd)).getLsbD (k - 7) = false := by
        unfold nodeHiBit; rw [show k - 7 = (k - 8) + 1 by omega]
        cases nd.getLsbD 128 <;> (rw [← BitVec.testBit_toNat]; simp [Nat.testBit_succ])
      have h4 : nd.toNat.testBit (121 + k) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h1, h2, h3, h4]

theorem node_hiDig_merkle {e : Nat} {nd : Node} (hm : InMerkle e nd) :
    nodeLo1 nd >>> (56 : Nat) = BitVec.ofNat 64 (nd.toNat / 2 ^ 120) := by
  have hlt : nd.toNat < 2 ^ 128 := lt_trans hm (merkleRadix_lt e)
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_ushiftRight, nodeLo1, BitVec.getLsbD_extractLsb']
  have hrhs : (BitVec.ofNat 64 (nd.toNat / 2 ^ 120)).getLsbD k = nd.toNat.testBit (120 + k) := by
    rw [← BitVec.testBit_toNat, bv_ofNat_toNat_of_lt (by omega : nd.toNat / 2 ^ 120 < 2 ^ 64),
      Nat.testBit_div_two_pow, Nat.add_comm]
  rw [hrhs]
  by_cases hk8 : k < 8
  · simp only [show 56 + k < 64 by omega, decide_true, Bool.true_and, ← BitVec.testBit_toNat,
      show 64 + (56 + k) = 120 + k by omega]
  · have h1 : ¬ (56 + k < 64) := by omega
    have h4 : nd.toNat.testBit (120 + k) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [h1, h4]

theorem node_bit120_word (nd : Node) :
    (nodeLo1 nd >>> (56 : Nat)) &&& 1#64 = BitVec.ofNat 64 (if nd.getLsbD 120 then 1 else 0) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, nodeLo1, BitVec.getLsbD_extractLsb']
  cases k with
  | zero =>
    simp only [show (0 : Nat) + 56 < 64 by decide, decide_true, Bool.true_and, Nat.add_zero,
      show 64 + 56 = 120 from rfl, show (1#64 : Word).getLsbD 0 = true from rfl, Bool.and_true]
    cases nd.getLsbD 120 <;> rfl
  | succ k' =>
    have h1 : (1#64 : Word).getLsbD (k' + 1) = false := by
      rw [← BitVec.testBit_toNat, show (1#64 : Word).toNat = 1 from rfl, Nat.testBit_succ]; simp
    have h2 : (BitVec.ofNat 64 (if nd.getLsbD 120 then 1 else 0)).getLsbD (k' + 1) = false := by
      cases nd.getLsbD 120 <;> (rw [← BitVec.testBit_toNat]; simp [Nat.testBit_succ])
    rw [h1, h2, Bool.and_false]

theorem encodeSig_byte_r0c_lo (p : ParsedSig) (i b : Nat) (hi : i < 133) (hb : b < 8) :
    (encodeSig p).extractLsb' (8 * (15 * i + b)) 8 = (nodeLo0 (p.chainLike ⟨i, hi⟩)).extractLsb' (8 * b) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [encodeSig, getLsbD_bitVecOfFn, nodeLo0, BitVec.getLsbD_extractLsb',
    show 8 * (15 * i + b) + bit < 8 * S_BYTES by unfold S_BYTES; omega,
    show 8 * (15 * i + b) + bit < BIT_OFF_R1 by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    show (8 * (15 * i + b) + bit) / 120 = i by omega,
    show (8 * (15 * i + b) + bit) % 120 = 8 * b + bit by omega,
    show 8 * b + bit < 64 by omega, hi, hbit, ↓reduceDIte, decide_true, Bool.true_and, Nat.zero_add]

theorem encodeSig_byte_r0c_hi (p : ParsedSig) (i b : Nat) (hi : i < 133) (hb : b < 7) :
    (encodeSig p).extractLsb' (8 * (15 * i + 8 + b)) 8 = (nodeLo1 (p.chainLike ⟨i, hi⟩)).extractLsb' (8 * b) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [encodeSig, getLsbD_bitVecOfFn, nodeLo1, BitVec.getLsbD_extractLsb',
    show 8 * (15 * i + 8 + b) + bit < 8 * S_BYTES by unfold S_BYTES; omega,
    show 8 * (15 * i + 8 + b) + bit < BIT_OFF_R1 by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    show (8 * (15 * i + 8 + b) + bit) / 120 = i by omega,
    show (8 * (15 * i + 8 + b) + bit) % 120 = 64 + (8 * b + bit) by omega,
    show 8 * b + bit < 64 by omega, hi, hbit, ↓reduceDIte, decide_true, Bool.true_and]

theorem encodeSig_byte_r0m_lo (p : ParsedSig) (j b : Nat) (hj : j < 37) (hb : b < 8) :
    (encodeSig p).extractLsb' (8 * (1995 + 15 * j + b)) 8 = (nodeLo0 (p.merkle ⟨j, hj⟩)).extractLsb' (8 * b) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [encodeSig, getLsbD_bitVecOfFn, nodeLo0, BitVec.getLsbD_extractLsb',
    show 8 * (1995 + 15 * j + b) + bit < 8 * S_BYTES by unfold S_BYTES; omega,
    show 8 * (1995 + 15 * j + b) + bit < BIT_OFF_R1 by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    show (8 * (1995 + 15 * j + b) + bit) / 120 = N_CHAIN_LIKE + j by unfold N_CHAIN_LIKE; omega,
    show ¬ (N_CHAIN_LIKE + j < N_CHAIN_LIKE) by omega,
    show (8 * (1995 + 15 * j + b) + bit) % 120 = 8 * b + bit by omega,
    show N_CHAIN_LIKE + j - N_CHAIN_LIKE = j by omega,
    show 8 * b + bit < 64 by omega, hbit, ↓reduceDIte, decide_true, Bool.true_and, Nat.zero_add]

theorem encodeSig_byte_r0m_hi (p : ParsedSig) (j b : Nat) (hj : j < 37) (hb : b < 7) :
    (encodeSig p).extractLsb' (8 * (1995 + 15 * j + 8 + b)) 8 = (nodeLo1 (p.merkle ⟨j, hj⟩)).extractLsb' (8 * b) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [encodeSig, getLsbD_bitVecOfFn, nodeLo1, BitVec.getLsbD_extractLsb',
    show 8 * (1995 + 15 * j + 8 + b) + bit < 8 * S_BYTES by unfold S_BYTES; omega,
    show 8 * (1995 + 15 * j + 8 + b) + bit < BIT_OFF_R1 by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    show (8 * (1995 + 15 * j + 8 + b) + bit) / 120 = N_CHAIN_LIKE + j by unfold N_CHAIN_LIKE; omega,
    show ¬ (N_CHAIN_LIKE + j < N_CHAIN_LIKE) by omega,
    show (8 * (1995 + 15 * j + 8 + b) + bit) % 120 = 64 + (8 * b + bit) by omega,
    show N_CHAIN_LIKE + j - N_CHAIN_LIKE = j by omega,
    show 8 * b + bit < 64 by omega, hbit, ↓reduceDIte, decide_true, Bool.true_and]

theorem encodeSig_byte_r1_lo (p : ParsedSig) (c b : Nat) (hc : c < 5) (hb : b < 8) :
    (encodeSig p).extractLsb' (8 * (2550 + 13 * c + b)) 8 =
      (BitVec.ofNat 64 (p.carryRem ⟨c, hc⟩ % 2 ^ 64)).extractLsb' (8 * b) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [encodeSig, getLsbD_bitVecOfFn,
    show 8 * (2550 + 13 * c + b) + bit < 8 * S_BYTES by unfold S_BYTES; omega,
    show ¬ (8 * (2550 + 13 * c + b) + bit < BIT_OFF_R1) by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    show 8 * (2550 + 13 * c + b) + bit < BIT_OFF_R2 by unfold BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    show (8 * (2550 + 13 * c + b) + bit - BIT_OFF_R1) / 104 = c by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    show (8 * (2550 + 13 * c + b) + bit - BIT_OFF_R1) % 104 = 8 * b + bit by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    hbit, ↓reduceDIte, decide_true, Bool.true_and]
  rw [← BitVec.testBit_toNat, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 64)),
    Nat.testBit_mod_two_pow]
  simp only [show 8 * b + bit < 64 by omega, decide_true, Bool.true_and]

theorem encodeSig_byte_r1_hi (p : ParsedSig) (c b : Nat) (hc : c < 5) (hb : b < 5)
    (hremLt : p.carryRem ⟨c, hc⟩ < 2 ^ 128) :
    (encodeSig p).extractLsb' (8 * (2550 + 13 * c + 8 + b)) 8 =
      (BitVec.ofNat 64 (p.carryRem ⟨c, hc⟩ / 2 ^ 64)).extractLsb' (8 * b) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [encodeSig, getLsbD_bitVecOfFn,
    show 8 * (2550 + 13 * c + 8 + b) + bit < 8 * S_BYTES by unfold S_BYTES; omega,
    show ¬ (8 * (2550 + 13 * c + 8 + b) + bit < BIT_OFF_R1) by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    show 8 * (2550 + 13 * c + 8 + b) + bit < BIT_OFF_R2 by unfold BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    show (8 * (2550 + 13 * c + 8 + b) + bit - BIT_OFF_R1) / 104 = c by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    show (8 * (2550 + 13 * c + 8 + b) + bit - BIT_OFF_R1) % 104 = 64 + (8 * b + bit) by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    hbit, ↓reduceDIte, decide_true, Bool.true_and]
  rw [← BitVec.testBit_toNat, bv_ofNat_toNat_of_lt (by omega : p.carryRem ⟨c, hc⟩ / 2 ^ 64 < 2 ^ 64),
    Nat.testBit_div_two_pow]; congr 1; omega

theorem encodeSig_byte_r2_rlo (p : ParsedSig) (b : Nat) (hb : b < 8) :
    (encodeSig p).extractLsb' (8 * (2615 + b)) 8 =
      (BitVec.ofNat 64 (p.r.toNat % 2 ^ 64)).extractLsb' (8 * b) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [encodeSig, getLsbD_bitVecOfFn,
    show 8 * (2615 + b) + bit < 8 * S_BYTES by unfold S_BYTES; omega,
    show ¬ (8 * (2615 + b) + bit < BIT_OFF_R1) by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    show ¬ (8 * (2615 + b) + bit < BIT_OFF_R2) by unfold BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    show 8 * (2615 + b) + bit < BIT_OFF_MID by unfold BIT_OFF_MID BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    show 8 * (2615 + b) + bit - BIT_OFF_R2 = 8 * b + bit by unfold BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    hbit, ↓reduceDIte, decide_true, Bool.true_and]
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat,
    bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 64)),
    Nat.testBit_mod_two_pow]
  simp only [show 8 * b + bit < 64 by omega, decide_true, Bool.true_and]

theorem encodeSig_byte_r2_rhi (p : ParsedSig) (b : Nat) (hb : b < 3) :
    (encodeSig p).extractLsb' (8 * (2623 + b)) 8 =
      (BitVec.ofNat 64 (p.r.toNat / 2 ^ 64)).extractLsb' (8 * b) 8 := by
  have hrlt : p.r.toNat < 2 ^ 95 := p.r.isLt
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [encodeSig, getLsbD_bitVecOfFn,
    show 8 * (2623 + b) + bit < 8 * S_BYTES by unfold S_BYTES; omega,
    show ¬ (8 * (2623 + b) + bit < BIT_OFF_R1) by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    show ¬ (8 * (2623 + b) + bit < BIT_OFF_R2) by unfold BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    show 8 * (2623 + b) + bit < BIT_OFF_MID by unfold BIT_OFF_MID BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    show 8 * (2623 + b) + bit - BIT_OFF_R2 = 64 + (8 * b + bit) by unfold BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    hbit, ↓reduceDIte, decide_true, Bool.true_and]
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat,
    bv_ofNat_toNat_of_lt (by omega : p.r.toNat / 2 ^ 64 < 2 ^ 64),
    Nat.testBit_div_two_pow, Nat.add_comm]

theorem encodeSig_byte_r2_mid (p : ParsedSig) (w : Word) (half b : Nat)
    (hhalf : half = 0 ∨ half = 1) (hb : b < 8)
    (hw : ∀ (bit : Nat) (hbit : bit < 64), w.getLsbD bit = (p.chainLike ⟨64 * half + bit, by unfold N_CHAIN_LIKE; omega⟩).getLsbD 120) :
    (encodeSig p).extractLsb' (8 * (2626 + 8 * half + b)) 8 = w.extractLsb' (8 * b) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [encodeSig, getLsbD_bitVecOfFn,
    show 8 * (2626 + 8 * half + b) + bit < 8 * S_BYTES by unfold S_BYTES; omega,
    show ¬ (8 * (2626 + 8 * half + b) + bit < BIT_OFF_R1) by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    show ¬ (8 * (2626 + 8 * half + b) + bit < BIT_OFF_R2) by unfold BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    show ¬ (8 * (2626 + 8 * half + b) + bit < BIT_OFF_MID) by unfold BIT_OFF_MID BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    show 8 * (2626 + 8 * half + b) + bit < BIT_OFF_SMALL by unfold BIT_OFF_SMALL BIT_OFF_R2 REGION0_BYTES REGION1_BYTES REGION2_BYTES; omega,
    show 8 * (2626 + 8 * half + b) + bit - BIT_OFF_MID = 64 * half + (8 * b + bit) by unfold BIT_OFF_MID BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    hbit, ↓reduceDIte, decide_true, Bool.true_and]
  exact (hw (8 * b + bit) (by omega)).symm

theorem smallDigitsOf_getD_eq (p : ParsedSig) :
    (∀ (l : Nat) (hl : l < 4), (smallDigitsOf p).getD l 0 = p.rHt ⟨l, hl⟩) ∧
    (∀ (c : Nat) (hc : c < 5), (smallDigitsOf p).getD (4 + c) 0 = p.carryRem ⟨c, hc⟩ / 2 ^ 104) ∧
    (∀ (i : Nat) (hi : i < 133), (smallDigitsOf p).getD (11 + i) 0 = (p.chainLike ⟨i, hi⟩).toNat / 2 ^ 121) ∧
    (∀ (j : Nat) (hj : j < 37), (smallDigitsOf p).getD (144 + j) 0 = (p.merkle ⟨j, hj⟩).toNat / 2 ^ 120) := by
  have hget : ∀ (l1 l2 : List Nat) (k : Nat),
      (l1 ++ l2).getD k 0 = if k < l1.length then l1.getD k 0 else l2.getD (k - l1.length) 0 := by
    intro l1 l2 k; simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
    split_ifs <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hl; unfold smallDigitsOf; rcases l with _ | _ | _ | _ | k <;> (try rfl); omega
  · intro c hc; unfold smallDigitsOf; rcases c with _ | _ | _ | _ | _ | k <;> (try rfl); omega
  · intro i hi; unfold smallDigitsOf
    rw [hget _ _ (11 + i)]; simp only [List.length_cons, List.length_nil]
    rw [if_neg (by omega), show (11 + i) - 11 = i by omega]
    by_cases hi5 : i < 5
    · rw [hget _ _ i, if_pos (by simp [N_STEP1]; exact hi5)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, N_STEP1, hi5, ParsedSig.chainLike]
    · rw [hget _ _ i, if_neg (by simp [N_STEP1]; omega), show (List.map _ (List.finRange N_STEP1)).length = 5 by simp [N_STEP1]]
      rw [hget _ _ (i - 5), if_pos (by simp [N_CHAINS]; omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, N_STEP1, N_CHAINS, hi5, show i - 5 < 128 by omega, ParsedSig.chainLike]
  · intro j hj; unfold smallDigitsOf
    rw [hget _ _ (144 + j)]; simp only [List.length_cons, List.length_nil]
    rw [if_neg (by omega), show (144 + j) - 11 = 133 + j by omega]
    rw [hget _ _ (133 + j), if_neg (by simp [N_STEP1]; omega), show (List.map _ (List.finRange N_STEP1)).length = 5 by simp [N_STEP1]]
    rw [hget _ _ (133 + j - 5), if_neg (by simp [N_CHAINS]; omega), show (List.map _ (List.finRange N_CHAINS)).length = 128 by simp [N_CHAINS]]
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, N_MERKLE_UNCARRY, show 133 + j - 5 - 128 = j by omega, hj]

theorem rHi_word_eq (p : ParsedSig) :
    (BitVec.ofNat 64 (p.r.toNat / 2 ^ 64) >>> (24 : Nat)) &&& 511#64 =
      BitVec.ofNat 64 ((smallDigitsOf p).getD 10 0) := by
  have hrlt : p.r.toNat < 2 ^ 95 := p.r.isLt
  have h10 : (smallDigitsOf p).getD 10 0 = (p.r.extractLsb' 88 7).toNat := rfl
  rw [h10, BitVec.extractLsb'_toNat]
  apply BitVec.eq_of_toNat_eq
  rw [show (511#64 : Word) = BitVec.ofNat 64 (2 ^ 9 - 1) from rfl,
    bv_and_mask_toNat _ 9 (by decide), BitVec.toNat_ushiftRight,
    bv_ofNat_toNat_of_lt (by omega : p.r.toNat / 2 ^ 64 < 2 ^ 64),
    Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
    show 2 ^ 64 * 2 ^ 24 = 2 ^ 88 by decide, Nat.shiftRight_eq_div_pow,
    bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 2 ^ 7)) (by decide))]
  omega

theorem mid7_word_eq (p : ParsedSig) (s5 : Word)
    (hs5 : ∀ k < 64, s5.getLsbD k = if hk : k < 5 then (p.chainLike ⟨128 + k, by unfold N_CHAIN_LIKE; omega⟩).getLsbD 120 else false) :
    s5 = BitVec.ofNat 64 ((smallDigitsOf p).getD 9 0) := by
  have hsum : (∑ k ∈ Finset.range 5,
        if hk : k < 5 then if (p.chains ⟨123 + k, by unfold N_CHAINS; omega⟩).getLsbD 120 then 2 ^ k else 0 else 0) =
      (if (p.chainLike ⟨128, by decide⟩).getLsbD 120 then 1 else 0) +
      (if (p.chainLike ⟨129, by decide⟩).getLsbD 120 then 2 else 0) +
      (if (p.chainLike ⟨130, by decide⟩).getLsbD 120 then 4 else 0) +
      (if (p.chainLike ⟨131, by decide⟩).getLsbD 120 then 8 else 0) +
      (if (p.chainLike ⟨132, by decide⟩).getLsbD 120 then 16 else 0) := by
    simp [Finset.sum_range_succ, ParsedSig.chainLike, N_STEP1]
  have h9 : (smallDigitsOf p).getD 9 0 =
      ∑ k ∈ Finset.range 5,
        if hk : k < 5 then if (p.chains ⟨123 + k, by unfold N_CHAINS; omega⟩).getLsbD 120 then 2 ^ k else 0 else 0 := rfl
  have hmid9 : (smallDigitsOf p).getD 9 0 < 32 := by
    rw [h9, hsum]
    repeat (first | split_ifs | omega)
  have htb : ∀ (c0 c1 c2 c3 c4 : Bool) (k : Fin 5),
      ((if c0 then 1 else 0) + (if c1 then 2 else 0) + (if c2 then 4 else 0) + (if c3 then 8 else 0) + (if c4 then 16 else 0)).testBit k.val =
      match k.val with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | _ => c4 := by decide
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [hs5 k hk]
  have hrhs : (BitVec.ofNat 64 ((smallDigitsOf p).getD 9 0)).getLsbD k = ((smallDigitsOf p).getD 9 0).testBit k := by
    rw [← BitVec.testBit_toNat, bv_ofNat_toNat_of_lt (by omega : (smallDigitsOf p).getD 9 0 < 2 ^ 64)]
  rw [hrhs, h9, hsum]
  by_cases hk6 : k < 5
  · have htbk := htb ((p.chainLike ⟨128, by decide⟩).getLsbD 120) ((p.chainLike ⟨129, by decide⟩).getLsbD 120) ((p.chainLike ⟨130, by decide⟩).getLsbD 120) ((p.chainLike ⟨131, by decide⟩).getLsbD 120) ((p.chainLike ⟨132, by decide⟩).getLsbD 120)
      ⟨k, hk6⟩
    rw [htbk]
    interval_cases k <;> rfl
  · have hlt64 : ((if (p.chainLike ⟨128, by decide⟩).getLsbD 120 then 1 else 0) +
      (if (p.chainLike ⟨129, by decide⟩).getLsbD 120 then 2 else 0) +
      (if (p.chainLike ⟨130, by decide⟩).getLsbD 120 then 4 else 0) +
      (if (p.chainLike ⟨131, by decide⟩).getLsbD 120 then 8 else 0) +
      (if (p.chainLike ⟨132, by decide⟩).getLsbD 120 then 16 else 0)) < 2 ^ 5 := by
      repeat (first | split_ifs | omega)
    simp only [hk6, ↓reduceDIte]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt64 (Nat.pow_le_pow_right (by decide) (by omega)))).symm

end ShrincsGolfCandidate.M167_2832.Machine.SgPackSigCommon
