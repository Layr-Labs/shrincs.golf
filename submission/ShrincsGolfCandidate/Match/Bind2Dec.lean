import ShrincsGolfCandidate.Match.Bind2Codec

/-!
# An encoded signature decodes to itself (`Bind2Dec.lean`)

`decode_encode`, as in `S2795/CodecProof.lean`. With `encode_decode` of `Bind2Codec.lean`, encodable signatures and accepted strings correspond one to one.
-/

namespace ShrincsGolfCandidate.S2769.Bind2

open ShrincsGolf ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.encode FracCodec.valid FracCodec.valid_iff_getD FracCodec.encode_lt FracCodec.decodeChecked_encode)
open ShrincsGolfCandidate.S2795.CodecBits (extract_eq split_chain)

theorem valid_smallDigits {p : ParsedSig} (h : Encodable p) : FracCodec.valid smallRad (smallDigits p) = true := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [FracCodec.valid_iff_getD, smallDigits_length, smallRad_length]
  refine ⟨rfl, fun i hi => ?_⟩
  rcases idx_cases hi with hi | ⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩
  · rw [dig_head p hi, rad_head hi]
    interval_cases i
    · exact h1 0
    · exact h1 1
    · exact h1 2
    · exact h1 3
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
    · have h5b : ∀ b0 b1 b2 : Bool, b0.toNat + 2 * b1.toNat + 4 * b2.toNat < 2 ^ 3 := by decide
      exact h5b _ _ _
    · exact Nat.zero_lt_one
    · exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 h5
  · rw [dig_chain p hk, rad_chain hk, chainLike_succ p ⟨k, hk⟩]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (h6 _)
  · rw [dig_node p hj, rad_node hj, hiN_val p ⟨j, hj⟩]; exact h7 _

/-! ### Fields of an encoded signature -/

section
variable (p : ParsedSig)

theorem enc_lo {i : Nat} (h : i ≤ N_CHAINS) : ((encodeSig p).extractLsb' (120 * i) 120).toNat = (p.chainLike i).toNat % 2 ^ 120 := by
  have h' : i ≤ 132 := h
  refine extract_eq _ _ _ _ fun k hk => ?_
  rw [bits_encode p (by omega), if_pos (by rw [offs.1]; omega), show (120 * i + k) / 120 = i by omega, show (120 * i + k) % 120 = k by omega, BitVec.testBit_toNat]
theorem enc_stream : (encodeSig p).extractLsb' OFF_STREAM STREAM_BITS = p.stream := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, -, -⟩ := offs
  have o10 := off_bit
  refine BitVec.eq_of_toNat_eq ((extract_eq _ _ _ p.stream.toNat fun k hk => ?_).trans (Nat.mod_eq_of_lt p.stream.isLt))
  rw [bits_encode p (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega), Nat.add_sub_cancel_left, BitVec.testBit_toNat]
theorem enc_salt_high : ((encodeSig p).extractLsb' 20074 4).toNat = p.r.toNat / 2 ^ SALT_LO := by
  have ht : p.r.toNat / 2 ^ SALT_LO < 2 ^ 4 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact p.r.isLt
  refine (extract_eq _ _ _ _ fun k hk => ?_).trans (Nat.mod_eq_of_lt ht)
  have := offs.1
  have := off_bit
  rw [bits_encode p (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega),
    Nat.add_sub_cancel_left, Nat.testBit_div_two_pow, BitVec.testBit_toNat, Nat.add_comm k SALT_LO]
theorem enc_carry {c : Nat} (h : c < 4) : ((encodeSig p).extractLsb' (OFF_CARRY + 104 * c) 104).toNat = p.carried c % 2 ^ 104 := by
  refine extract_eq _ _ _ _ fun k hk => ?_
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, -, -⟩ := offs
  have o10 := off_bit
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show (OFF_CARRY + 104 * c + k - OFF_CARRY) / 104 = c by omega, show (OFF_CARRY + 104 * c + k - OFF_CARRY) % 104 = k by omega]
theorem enc_top : ((encodeSig p).extractLsb' OFF_TOP 80).toNat = p.authTopRem % 2 ^ 80 := by
  refine extract_eq _ _ _ _ fun k hk => ?_
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, -, -⟩ := offs
  have o10 := off_bit
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
theorem enc_salt : ((encodeSig p).extractLsb' OFF_SALT SALT_LO).toNat = p.r.toNat % 2 ^ SALT_LO := by
  refine extract_eq _ _ _ _ fun k hk => ?_
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, -, -⟩ := offs
  have o10 := off_bit
  have hk' : k < 88 := hk
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    Nat.add_sub_cancel_left, BitVec.testBit_toNat]
theorem enc_bit {j : Nat} (hj : j < 2) : (encodeSig p).getLsbD (OFF_BIT + j) = (p.chainLike (128 + j)).getLsbD 120 := by
  obtain ⟨o1, o2, o3, -⟩ := offs
  have o10 := off_bit
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
theorem enc_mid {i : Nat} (h : i < 128) : (encodeSig p).getLsbD (OFF_MID + i) = (p.chainLike i).getLsbD 120 := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, -, -⟩ := offs
  have o10 := off_bit
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega), Nat.add_sub_cancel_left]
variable {p} in
theorem enc_small (h : Encodable p) : ((encodeSig p).extractLsb' OFF_SMALL (8 * SMALL_BYTES)).toNat = FracCodec.encode smallRad (smallDigits p) := by
  have hl := lt_of_lt_of_le (FracCodec.encode_lt (valid_smallDigits h)) smallRad_prod
  rw [extract_eq _ _ _ (FracCodec.encode smallRad (smallDigits p)) fun k hk => ?_, Nat.mod_eq_of_lt hl]
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, -, o9⟩ := offs
  have o10 := off_bit
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), Nat.add_sub_cancel_left]

/-! ### Decoding -/

theorem dec_bit {i : Nat} (h : i ≤ N_CHAINS) : bitN (encodeSig p) (smallDigits p) i = (p.chainLike i).getLsbD 120 := by
  have h' : i ≤ 132 := h
  unfold bitN
  by_cases hi : i < 128
  · rw [if_pos hi, enc_mid p hi]
  · rw [if_neg hi]
    by_cases h8 : i < 130
    · rw [if_pos h8, enc_bit p (show i - 128 < 2 by omega), show 128 + (i - 128) = i by omega]
    rw [if_neg h8, dig_head p (by decide)]
    have htb : ∀ b0 b1 b2 : Bool, ∀ k < 3, (b0.toNat + 2 * b1.toNat + 4 * b2.toNat).testBit k =
        if k = 0 then b0 else if k = 1 then b1 else b2 := by decide
    rw [show (headDig p).getD 14 0 = ((p.chainLike 130).getLsbD 120).toNat + 2 * ((p.chainLike 131).getLsbD 120).toNat +
        4 * ((p.chainLike 132).getLsbD 120).toNat from rfl,
      htb _ _ _ (i - 130) (by omega)]
    obtain rfl | rfl | rfl : i = 130 ∨ i = 131 ∨ i = 132 := by omega
    all_goals first | rfl | simp
theorem dig_like {i : Nat} (h : i ≤ N_CHAINS) : (smallDigits p).getD (16 + i) 0 = (p.chainLike i).toNat / 2 ^ 121 := by
  rcases i with _ | i
  · exact dig_head p (by decide)
  · rw [show 16 + (i + 1) = 17 + i by omega, dig_chain p (by omega), Nat.add_comm 1 i]
theorem dec_chain {i : Nat} (h : i ≤ N_CHAINS) : chainN (encodeSig p) (smallDigits p) i = p.chainLike i := by
  rw [chainN, dec_bit p h, dig_like p h, enc_lo p h, split_chain]
  exact BitVec.ofNat_toNat _ _
theorem dec_carry {c : Nat} (h : c < 4) : carryN (encodeSig p) (smallDigits p) c = p.carried c := by
  rw [carryN, enc_carry p h, dig_head p (by omega), show (headDig p).getD (10 + c) 0 = p.carried c / 2 ^ 104 by interval_cases c <;> rfl, Nat.mod_add_div']

theorem asm_encode : asm (encodeSig p) (smallDigits p) = p := by
  have e1 : saltN (encodeSig p) (smallDigits p) = p.r := by
    rw [saltN, enc_salt, enc_salt_high, Nat.mod_add_div']
    exact BitVec.ofNat_toNat _ _
  have e2 : (fun l : Fin 4 => (smallDigits p).getD l.val 0) = p.ctr := by
    funext l; rw [dig_head p (by omega)]; fin_cases l <;> rfl
  have e3 : (fun t : Fin 5 => (smallDigits p).getD (4 + t.val) 0) = p.nonce := by
    funext t; rw [dig_head p (by omega)]; fin_cases t <;> rfl
  have e4 : topN (encodeSig p) (smallDigits p) = p.authTopRem := by
    rw [topN, enc_top, dig_head p (by decide), show (headDig p).getD 9 0 = p.authTopRem / 2 ^ 80 from rfl, Nat.mod_add_div']
  have e5 : (fun l : Fin 4 => carryN (encodeSig p) (smallDigits p) l.val) = p.auth0Rem := by
    funext l; rw [dec_carry p l.isLt]; exact dif_pos l.isLt
  have e6 : (fun i : Fin N_CHAINS => chainN (encodeSig p) (smallDigits p) (1 + i.val)) = p.chains := by
    funext i; rw [dec_chain p (by omega), chainLike_succ]
  have e7 : (fun j : Fin N_MERKLE => (smallDigits p).getD (17 + N_CHAINS + j.val) 0) = p.hi := by
    funext j; rw [dig_node p j.isLt, hiN_val]
  rw [asm, e1, e2, e3, e4, e5, e6, e7, dec_chain p (Nat.zero_le _), enc_stream]
  rfl
end

/-- **Completeness of the encoding.** -/
theorem decode_encode {p : ParsedSig} (h : Encodable p) : decodeSig (encodeSig p) = some p := by
  rw [decodeSig_eq, enc_small h, FracCodec.decodeChecked_encode (valid_smallDigits h), Option.map_some, asm_encode]

end ShrincsGolfCandidate.S2769.Bind2
