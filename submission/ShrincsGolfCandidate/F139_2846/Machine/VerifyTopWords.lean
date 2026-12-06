import ShrincsGolfCandidate.F139_2846.Machine.VerifyTopIdeal

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyTopWords

open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.DigitsCarry
open ShrincsGolfCandidate.F139_2846.Machine.Base

abbrev lo (n : Nat) : Word := BitVec.ofNat 64 n
abbrev hi (n : Nat) : Word := BitVec.ofNat 64 (n / 2 ^ 64)

def lowCarry (x y : Word) : Word := if (x + y).ult x then 1#64 else 0#64

theorem lo_add (n m : Nat) : lo (n + m) = lo n + lo m := (bv_ofNat_add n m).symm

/-- Adding a word to a double word propagates the unsigned carry. -/
theorem hi_add (n m : Nat) (hm : m < 2 ^ 64) :
    hi (n + m) = hi n + lowCarry (lo n) (lo m) := by
  have carry (x : Word) :
      lowCarry x (lo m) = if x.toNat + m < 2 ^ 64 then 0#64 else 1#64 := by
    unfold lowCarry
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, bv_ofNat_toNat_of_lt hm]
    by_cases h : x.toNat + m < 2 ^ 64
    · have h' : ¬(x.toNat + m) % 2 ^ 64 < x.toNat := by rw [Nat.mod_eq_of_lt h]; omega
      simp only [h, h', if_false, if_true]
    · have h' : (x.toNat + m) % 2 ^ 64 < x.toNat := by
        have hsum : x.toNat + m < 2 ^ 64 + 2 ^ 64 := by have := x.isLt; omega
        have he : x.toNat + m = (x.toNat + m - 2 ^ 64) + 2 ^ 64 := by omega
        rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      simp only [h, h', if_false, if_true]
  rw [carry, BitVec.toNat_ofNat]
  split
  · have he : (n + m) / 2 ^ 64 = n / 2 ^ 64 := by omega
    simp only [hi, he, BitVec.add_zero]
  · have he : (n + m) / 2 ^ 64 = n / 2 ^ 64 + 1 := by omega
    simp only [hi, he]
    exact lo_add _ _

theorem node_words (n : Nat) (hn : n < M_A) :
    packNodeM (nodeMOfNat n) = (lo n, hi n) := by
  refine Prod.ext (show (packNodeM (nodeMOfNat n)).1 = lo n from rfl) ?_
  change (packNodeM (nodeMOfNat n)).2 = hi n
  apply BitVec.eq_of_toNat_eq
  rw [packNodeM_snd_toNat]
  simp only [nodeMOfNat, BitVec.toNat_ofNat, M_A] at *
  omega

theorem side (pos : Nat) (hp : pos < 2 ^ 37) :
    (lo pos <<< 27) >>> 63 =
      if pos / 2 ^ 36 % 2 = 0 then 0#64 else 1#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega)]
  have he : pos / 2 ^ 36 % 2 = pos / 2 ^ 36 := Nat.mod_eq_of_lt (by omega)
  rw [Nat.mod_eq_of_lt (by omega), he]
  split <;> rename_i h <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem valid (n : Nat) (hn : n < 2 ^ 128) :
    (hi n >>> 56).ult 139#64 = decide (n < M_A) := by
  simp only [BitVec.ult, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    bv_ofNat_toNat_of_lt (by omega : n / 2 ^ 64 < 2 ^ 64), BitVec.toNat_ofNat]
  change decide (n / 2 ^ 64 / 2 ^ 56 < 139) = decide (n < M_A)
  have he : n / 2 ^ 64 / 2 ^ 56 < 139 ↔ n < M_A := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by decide)]
    rfl
  simp only [he]

theorem candidate_lt (q : Fin qTopCap) (b : Fin K_bf) (payload : Nat)
    (ht : payload < BGS_T_MSG) : topCandidateNat q b payload < 2 ^ 128 := by
  have hq := q.isLt
  have hb := b.isLt
  unfold topCandidateNat
  change b.val < 12 at hb
  change payload < 110558 at ht
  change q.val < 139265281130042832972760286741626 at hq
  change (q.val * 12 + b.val) * 110558 + payload < 2 ^ 128
  omega

theorem compare_key (answer : BitVec 256) (pk : PublicKey) :
    (answer.extractLsb' 0 64 ^^^ pk.extractLsb' 0 64) |||
      (answer.extractLsb' 64 64 ^^^ pk.extractLsb' 64 64) = 0#64 ↔
      packNode16 (loNode answer) = pk := by
  rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, BitVec.xor_eq_zero_iff]
  constructor
  · rintro ⟨h0, h1⟩
    unfold packNode16 loNode
    rw [h0, h1]
    exact BitVec.extractLsb'_append_extractLsb'
  · intro h
    obtain ⟨h0,h1⟩ : (packNode16 (loNode answer)).extractLsb' 0 64 = pk.extractLsb' 0 64 ∧
        (packNode16 (loNode answer)).extractLsb' 64 64 = pk.extractLsb' 64 64 := by rw [h]; simp
    constructor
    · simpa only [packNode16, loNode, BitVec.extractLsb'_append_eq_right] using h0
    · simpa only [packNode16, loNode, BitVec.extractLsb'_append_eq_left] using h1

/-- The compiler multiplies the quotient by the top stride using a word
    multiplication for its low half and mulhu plus mul for its high half. -/
theorem stride_mul (n : Nat) :
    lo (n * M_TOP) = lo n * lo M_TOP ∧
    hi (n * M_TOP) = rv64_mulhu (lo n) (lo M_TOP) + hi n * lo M_TOP := by
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_mul, Nat.mul_mod_mod, Nat.mod_mul_mod]
  · have hh : rv64_mulhu (lo n) (lo M_TOP) = lo (n % 2 ^ 64 * M_TOP / 2 ^ 64) := by
      unfold rv64_mulhu
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
        BitVec.toNat_mul, BitVec.zeroExtend, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      change (n % 2 ^ 64 % 2 ^ 128 * (1326696 % 2 ^ 64 % 2 ^ 128) % 2 ^ 128 / 2 ^ 64) % 2 ^ 64 =
        n % 2 ^ 64 * 1326696 / 2 ^ 64 % 2 ^ 64
      rw [Nat.mod_eq_of_lt (by omega : n % 2 ^ 64 < 2 ^ 128)]
      change (n % 2 ^ 64 * 1326696 % 2 ^ 128 / 2 ^ 64) % 2 ^ 64 = _
      rw [Nat.mod_eq_of_lt (by omega : n % 2 ^ 64 * 1326696 < 2 ^ 128)]
    have he : n * M_TOP / 2 ^ 64 = n % 2 ^ 64 * M_TOP / 2 ^ 64 + n / 2 ^ 64 * M_TOP := by
      have hsplit : n * M_TOP = 2 ^ 64 * (n / 2 ^ 64 * M_TOP) + n % 2 ^ 64 * M_TOP := calc
        n * M_TOP = (n % 2 ^ 64 + 2 ^ 64 * (n / 2 ^ 64)) * M_TOP :=
          congrArg (· * M_TOP) (Nat.mod_add_div n (2 ^ 64)).symm
        _ = _ := by ring
      rw [hsplit, Nat.mul_add_div (by decide : 0 < 2 ^ 64), Nat.add_comm]
    rw [hh]
    change lo (n * M_TOP / 2 ^ 64) = _
    rw [he, lo_add]
    apply congrArg (lo (n % 2 ^ 64 * M_TOP / 2 ^ 64) + ·)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod, Nat.mod_mul_mod]

theorem payload_sign (payload : Nat) (ht : payload < BGS_T_MSG) :
    (lo payload).sshiftRight 63 = 0#64 := by
  have hn : payload < 2 ^ 63 := by
    change payload < 110558 at ht
    omega
  have hm : (lo payload).msb = false := by
    rw [BitVec.msb_eq_decide, bv_ofNat_toNat_of_lt (by omega)]
    exact decide_eq_false (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sshiftRight_of_msb_false hm, Nat.shiftRight_eq_div_pow,
    bv_ofNat_toNat_of_lt (by omega), Nat.div_eq_of_lt hn]
  rfl

end ShrincsGolfCandidate.F139_2846.Machine.VerifyTopWords
