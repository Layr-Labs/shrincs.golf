-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.Bind2Codec

/-!
# An encoded signature decodes to itself (`Bind2Dec.lean`)

`decode_encode`, as in `S2795/CodecProof.lean`. With `encode_decode` of `Bind2Codec.lean`, encodable signatures and accepted strings correspond one to one.
-/

namespace ShrincsGolfCandidate.S2769.Bind2

open ShrincsGolf ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.encode FracCodec.valid FracCodec.valid_iff_getD FracCodec.encode_lt FracCodec.decodeChecked_encode)
open ShrincsGolfCandidate.S2795.CodecBits (extract_eq)

theorem valid_smallDigits {p : ParsedSig} (h : Encodable p) : FracCodec.valid smallRad (smallDigits p) = true := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := h
  rw [FracCodec.valid_iff_getD, smallDigits_length, smallRad_length]
  refine ⟨rfl, fun i hi => ?_⟩
  rcases idx_cases hi with hi | ⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩
  · rw [dig_head p hi, rad_head hi]
    interval_cases i
    · exact h2 0
    · exact h2 1
    · exact h2 2
    · exact h2 3
    · exact h2 4
    · exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 h3
    · exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (h4 0)
    · exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (h4 1)
    · exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (h4 2)
    · exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (h4 3)
    · exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 h5
  · rw [dig_chain p hk, rad_chain hk, chainLike_succ p ⟨k, hk⟩]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (h6 _)
  · rw [dig_node p hj, rad_node hj, hiN_val p ⟨j, hj⟩]; exact h7 _

/-! ### Fields of an encoded signature -/

section
variable (p : ParsedSig)

theorem enc_lo {i : Nat} (h : i ≤ N_CHAINS) :
    ((encodeSig p).extractLsb' (OFF_CHAIN + 121 * i) 121).toNat = (p.chainLike i).toNat % 2 ^ 121 := by
  have h' : i ≤ 132 := h
  obtain ⟨o1,o2,-⟩ := offs
  refine extract_eq _ _ _ _ fun k hk => ?_
  rw [bits_encode p (by omega), if_neg (by omega), if_pos (by omega),
    show (OFF_CHAIN + 121 * i + k - OFF_CHAIN) / 121 = i by omega,
    show (OFF_CHAIN + 121 * i + k - OFF_CHAIN) % 121 = k by omega, BitVec.testBit_toNat]

theorem enc_salt : saltN (encodeSig p) = p.r := by
  refine BitVec.eq_of_toNat_eq ((extract_eq _ _ _ p.r.toNat fun k hk => ?_).trans (Nat.mod_eq_of_lt p.r.isLt))
  have hk' : k < 91 := hk
  rw [show OFF_SALT = 0 from rfl, Nat.zero_add, bits_encode p (by omega), if_pos hk, BitVec.testBit_toNat]

theorem enc_top : ((encodeSig p).extractLsb' OFF_TOP 80).toNat = p.authTopRem % 2 ^ 80 := by
  refine extract_eq _ _ _ _ fun k hk => ?_
  obtain ⟨o1,o2,o3,-⟩ := offs
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

theorem enc_carry {c : Nat} (h : c < 4) :
    ((encodeSig p).extractLsb' (OFF_CARRY + 105 * c) 105).toNat = p.carried c % 2 ^ 105 := by
  refine extract_eq _ _ _ _ fun k hk => ?_
  obtain ⟨o1,o2,o3,o4,-⟩ := offs
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show (OFF_CARRY + 105 * c + k - OFF_CARRY) / 105 = c by omega,
    show (OFF_CARRY + 105 * c + k - OFF_CARRY) % 105 = k by omega]

theorem enc_stream : (encodeSig p).extractLsb' OFF_STREAM STREAM_BITS = p.stream := by
  obtain ⟨o1,o2,o3,o4,o5,o6,-⟩ := offs
  refine BitVec.eq_of_toNat_eq ((extract_eq _ _ _ p.stream.toNat fun k hk => ?_).trans (Nat.mod_eq_of_lt p.stream.isLt))
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega), Nat.add_sub_cancel_left, BitVec.testBit_toNat]

variable {p} in
theorem enc_small (h : Encodable p) : ((encodeSig p).extractLsb' OFF_SMALL SMALL_BITS).toNat = FracCodec.encode smallRad (smallDigits p) := by
  have hl := lt_of_lt_of_le (FracCodec.encode_lt (valid_smallDigits h)) smallRad_prod
  rw [extract_eq _ _ _ (FracCodec.encode smallRad (smallDigits p)) fun k hk => ?_, Nat.mod_eq_of_lt hl]
  obtain ⟨o1,o2,o3,o4,o5,o6,o7,-⟩ := offs
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), Nat.add_sub_cancel_left]

theorem dig_like {i : Nat} (h : i ≤ N_CHAINS) : (smallDigits p).getD (10 + i) 0 = (p.chainLike i).toNat / 2 ^ 121 := by
  rcases i with _ | i
  · exact dig_head p (by decide)
  · rw [show 10 + (i + 1) = 11 + i by omega, dig_chain p (by omega), Nat.add_comm 1 i]
theorem dec_chain {i : Nat} (h : i ≤ N_CHAINS) : chainN (encodeSig p) (smallDigits p) i = p.chainLike i := by
  rw [chainN, dig_like p h, enc_lo p h, Nat.mod_add_div']
  exact BitVec.ofNat_toNat _ _
theorem dec_carry {c : Nat} (h : c < 4) : carryN (encodeSig p) (smallDigits p) c = p.carried c := by
  rw [carryN, enc_carry p h, dig_head p (by omega), show (headDig p).getD (6 + c) 0 = p.carried c / 2 ^ 105 by interval_cases c <;> rfl, Nat.mod_add_div']

theorem asm_encode (h : Encodable p) : asm (encodeSig p) (smallDigits p) = p := by
  have e2 : (fun _ : Fin 4 => 0) = p.ctr := by
    funext l
    have hc : p.ctr l < 1 := h.1 l
    omega
  have e3 : (fun t : Fin 5 => (smallDigits p).getD t.val 0) = p.nonce := by
    funext t; rw [dig_head p (by omega)]; fin_cases t <;> rfl
  have e4 : topN (encodeSig p) (smallDigits p) = p.authTopRem := by
    rw [topN, enc_top, dig_head p (by decide), show (headDig p).getD 5 0 = p.authTopRem / 2 ^ 80 from rfl, Nat.mod_add_div']
  have e5 : (fun l : Fin 4 => carryN (encodeSig p) (smallDigits p) l.val) = p.auth0Rem := by
    funext l; rw [dec_carry p l.isLt]; exact dif_pos l.isLt
  have e6 : (fun i : Fin N_CHAINS => chainN (encodeSig p) (smallDigits p) (1 + i.val)) = p.chains := by
    funext i; rw [dec_chain p (by omega), chainLike_succ]
  have e7 : (fun j : Fin N_MERKLE => (smallDigits p).getD (11 + N_CHAINS + j.val) 0) = p.hi := by
    funext j; rw [dig_node p j.isLt, hiN_val]
  rw [asm, enc_salt, e2, e3, e4, e5, e6, e7, dec_chain p (Nat.zero_le _), enc_stream]
  rfl
end

/-- **Completeness of the encoding.** -/
theorem decode_encode {p : ParsedSig} (h : Encodable p) : decodeSig (encodeSig p) = some p := by
  rw [decodeSig_eq, enc_salt, if_pos h.2.2.2.2.2.2.2, enc_small h,
    FracCodec.decodeChecked_encode (valid_smallDigits h), Option.map_some, asm_encode p h]

end ShrincsGolfCandidate.S2769.Bind2
