import ShrincsGolfCandidate.V3.SignFtsRefinement
import ShrincsGolfCandidate.R2a.Spec

/-!
Machine-level forms of R2a's radix-5 answer maps.

The helpers appended to the frozen-v3 signer compute the definitions in
`R2a.Requests` with shifts, masks, remainder and or.  These lemmas isolate the
bit-vector arithmetic from the block-refinement proofs.
-/

set_option Elab.async false

namespace ShrincsGolfCandidate.V3.R2aSigner

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon
open Requests SignFtsRefinement

/-- The high word produced by an `SC_*` helper. -/
def chainHi (hi digit : Word) : Word :=
  let d := digit % 5
  ((hi <<< 2) >>> 2) ||| (((d &&& 3) <<< 62))

/-- The full top-bit word produced by an `SC_*` helper. -/
def chainTop (digit : Word) : Word := (digit % 5) >>> 2

/-- The high word produced by an `SM_*` helper. -/
def merkleHi (hi digit : Word) : Word :=
  ((hi <<< 3) >>> 3) ||| ((digit % 5) <<< 61)

private theorem toNat_ofNat_mod (x : Word) (n : Nat) :
    (BitVec.ofNat 64 (x.toNat % n)).toNat = x.toNat % n :=
  word_toNat_of_lt _ ((Nat.mod_le _ _).trans_lt x.isLt)

private theorem umod_five (x : Word) :
    x % 5 = BitVec.ofNat 64 (x.toNat % 5) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, toNat_ofNat_mod]
  rfl

private theorem and_three (x : Word) :
    x &&& 3 = BitVec.ofNat 64 (x.toNat % 4) := by
  have h := maskShift x 0 2 (by decide)
  simpa using h

private theorem ushr_two (x : Word) :
    x >>> 2 = BitVec.ofNat 64 (x.toNat / 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact (word_toNat_of_lt _ ((Nat.div_le_self _ _).trans_lt x.isLt)).symm

private theorem low_sixty_two (x : Word) :
    (x <<< 2) >>> 2 = BitVec.ofNat 64 (x.toNat % 2 ^ 62) := by
  apply BitVec.eq_of_toNat_eq
  rw [word_toNat_of_lt _ ((Nat.mod_le _ _).trans_lt x.isLt)]
  exact low_toNat x 62 (by decide)

private theorem low_sixty_one (x : Word) :
    (x <<< 3) >>> 3 = BitVec.ofNat 64 (x.toNat % 2 ^ 61) := by
  apply BitVec.eq_of_toNat_eq
  rw [word_toNat_of_lt _ ((Nat.mod_le _ _).trans_lt x.isLt)]
  exact low_toNat x 61 (by decide)

private theorem extract_mod (ans : BitVec 256) (n : Nat) (hn : n ≤ 64) :
    (ans.extractLsb' 64 64).toNat % 2 ^ n = (ans.extractLsb' 64 n).toNat := by
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hn)

private theorem topBit64_ofNat_one (n : Nat) (hn : n < 2) :
    topBit64 (BitVec.ofNat 1 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [topBit64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- Natural-number form of `chainHi`. -/
theorem chainHi_eq (hi digit : Word) :
    chainHi hi digit = BitVec.ofNat 64 (hi.toNat % 2 ^ 62 + 2 ^ 62 * (digit.toNat % 5 % 4)) := by
  unfold chainHi
  dsimp only
  rw [umod_five, low_sixty_two, and_three, toNat_ofNat_mod,
    Nat.mul_comm (2 ^ 62) (digit.toNat % 5 % 4)]
  apply word_or_shift
  · exact Nat.mod_lt _ (Nat.two_pow_pos 62)
  · have hd : digit.toNat % 5 % 4 < 4 := Nat.mod_lt _ (by decide)
    have hl := Nat.mod_lt hi.toNat (Nat.two_pow_pos 62)
    norm_num at *
    omega

/-- Natural-number form of `merkleHi`. -/
theorem merkleHi_eq (hi digit : Word) :
    merkleHi hi digit = BitVec.ofNat 64 (hi.toNat % 2 ^ 61 + 2 ^ 61 * (digit.toNat % 5)) := by
  unfold merkleHi
  rw [umod_five, low_sixty_one, Nat.mul_comm (2 ^ 61) (digit.toNat % 5)]
  apply word_or_shift
  · exact Nat.mod_lt _ (Nat.two_pow_pos 61)
  · have hd : digit.toNat % 5 < 5 := Nat.mod_lt _ (by decide)
    have hl := Nat.mod_lt hi.toNat (Nat.two_pow_pos 61)
    norm_num at *
    omega

/-- The chain helper agrees with `R2a.Requests.loNode129`, component by component. -/
theorem chainHelper_lo (ans : BitVec 256) :
    ans.extractLsb' 0 64 = (R2a.Requests.loNode129 ans).1 := rfl

theorem chainHelper_hi (ans : BitVec 256) :
    chainHi (ans.extractLsb' 64 64) (ans.extractLsb' 128 64) =
      (R2a.Requests.loNode129 ans).2.1 := by
  rw [chainHi_eq, extract_mod ans 62 (by decide)]
  rfl

theorem chainHelper_top (ans : BitVec 256) :
    chainTop (ans.extractLsb' 128 64) = topBit64 (R2a.Requests.loNode129 ans).2.2 := by
  unfold chainTop R2a.Requests.loNode129 R2a.Requests.digit5
  rw [umod_five, ushr_two, toNat_ofNat_mod]
  have hd : (ans.extractLsb' 128 64).toNat % 5 < 5 := Nat.mod_lt _ (by decide)
  rw [topBit64_ofNat_one _ (by omega)]

/-- The Merkle helper agrees with `R2a.Requests.loNode`. -/
theorem merkleHelper_lo (ans : BitVec 256) :
    ans.extractLsb' 0 64 = (R2a.Requests.loNode ans).1 := rfl

theorem merkleHelper_hi (ans : BitVec 256) :
    merkleHi (ans.extractLsb' 64 64) (ans.extractLsb' 128 64) =
      (R2a.Requests.loNode ans).2 := by
  rw [merkleHi_eq, extract_mod ans 61 (by decide)]
  rfl

/-- Round-zero owner roots are stored in Merkle form, keeping the old top-bit slot. -/
def ownerStoredRoot (ri : Nat) (n : Node129) : Node129 :=
  if ri = 0 then
    ((R2a.Requests.chainToMerkle n).1, (R2a.Requests.chainToMerkle n).2, n.2.2)
  else n

/-- The digit reconstructed by item 7 from a chain node's two high pieces. -/
def item7Digit (hi top : Word) : Word := (hi >>> 62) ||| (top <<< 2)

/-- Item 7's converted high word. -/
def item7Hi (hi top : Word) : Word :=
  ((hi <<< 3) >>> 3) ||| ((item7Digit hi top) <<< 61)

private theorem ushr_sixty_two (x : Word) :
    x >>> 62 = BitVec.ofNat 64 (x.toNat / 2 ^ 62) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact (word_toNat_of_lt _ ((Nat.div_le_self _ _).trans_lt x.isLt)).symm

private theorem item7Digit_eq (hi : Word) (top : BitVec 1) :
    item7Digit hi (topBit64 top) = BitVec.ofNat 64 (hi.toNat / 2 ^ 62 + 4 * top.toNat) := by
  unfold item7Digit
  rw [ushr_sixty_two, show topBit64 top = BitVec.ofNat 64 top.toNat from rfl]
  rw [Nat.mul_comm 4 top.toNat]
  have hd0 : hi.toNat / 2 ^ 62 < 4 := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 62)).mpr
    exact hi.isLt
  apply word_or_shift
  · exact hd0
  · have hd : hi.toNat / 2 ^ 62 < 4 := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 62)).mpr
      exact hi.isLt
    have ht := top.isLt
    norm_num at *
    omega

theorem item7Helper_hi (n : Node129) :
    item7Hi n.2.1 (topBit64 n.2.2) = (R2a.Requests.chainToMerkle n).2 := by
  unfold item7Hi R2a.Requests.chainToMerkle
  rw [item7Digit_eq, low_sixty_one]
  rw [Nat.mul_comm (2 ^ 61) (n.2.1.toNat / 2 ^ 62 + 4 * n.2.2.toNat)]
  apply word_or_shift
  · exact Nat.mod_lt _ (Nat.two_pow_pos 61)
  · have hd : n.2.1.toNat / 2 ^ 62 < 4 := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 62)).mpr
      exact n.2.1.isLt
    have ht := n.2.2.isLt
    norm_num at *
    omega

/-- R2a's salt helper is exactly the appended shift pair. -/
theorem saltHelper_hi (ans : BitVec 256) :
    (((ans.extractLsb' 64 64) <<< 16) >>> 16) = (R2a.Requests.saltNode ans).2 := by
  apply BitVec.eq_of_toNat_eq
  rw [low_toNat _ 48 (by decide)]
  unfold R2a.Requests.saltNode R2a.Requests.rawNode
  rw [low_toNat _ 48 (by decide)]

/-- A raw 256-bit oracle answer (an R2a BGS or layer root) stored as four words at `a`. -/
def MemRoot (s : MachineState) (a : Nat) (r : BitVec 256) : Prop :=
  MemWord s a (r.extractLsb' 0 64) ∧ MemWord s (a + 8) (r.extractLsb' 64 64) ∧
    MemWord s (a + 16) (r.extractLsb' 128 64) ∧ MemWord s (a + 24) (r.extractLsb' 192 64)

theorem Frame.root {s t : MachineState} {p : Nat → Prop} {a : Nat} {r : BitVec 256}
    (hf : Frame s t p) (hb : a + 24 < 2 ^ 64) (h0 : ¬ p a) (h1 : ¬ p (a + 8)) (h2 : ¬ p (a + 16))
    (h3 : ¬ p (a + 24)) (hm : MemRoot s a r) : MemRoot t a r :=
  ⟨(hf a ((Nat.le_add_right a 24).trans_lt hb) h0).trans hm.1,
    (hf (a + 8) ((show a + 8 ≤ a + 24 by omega).trans_lt hb) h1).trans hm.2.1,
    (hf (a + 16) ((show a + 16 ≤ a + 24 by omega).trans_lt hb) h2).trans hm.2.2.1,
    (hf (a + 24) hb h3).trans hm.2.2.2⟩

end ShrincsGolfCandidate.V3.R2aSigner
