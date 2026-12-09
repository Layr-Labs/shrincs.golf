import ShrincsGolfCandidate.Match.Bind2Codec

/-!
# An encoded signature decodes to itself (`Bind2Dec.lean`)

`decode_encode`, as in `S2795/CodecProof.lean`. With `encode_decode` of `Bind2Codec.lean`, encodable signatures and accepted strings correspond one to one.
-/

namespace ShrincsGolfCandidate.S2769.Bind2

open ShrincsGolf ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.encode FracCodec.valid FracCodec.valid_iff_getD FracCodec.encode_lt FracCodec.decodeChecked_encode)
open ShrincsGolfCandidate.S2795.CodecBits (extract_eq split_chain)

theorem two_spec (f : Nat → Bool) : two f < 2 ^ 2 ∧ ∀ k < 2, (two f).testBit k = f k := by
  rw [two_eq]
  have h : ∀ a b : Bool, let x := (if a then 1 else 0) + (if b then 2 else 0)
      x < 2 ^ 2 ∧ x.testBit 0 = a ∧ x.testBit 1 = b := by decide +kernel
  obtain ⟨h, h0, h1⟩ := h (f 0) (f 1)
  refine ⟨h, fun k hk => ?_⟩
  interval_cases k <;> assumption

theorem valid_smallDigits {p : ParsedSig} (h : Encodable p) : FracCodec.valid smallRad (smallDigits p) = true := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [FracCodec.valid_iff_getD, smallDigits_length, smallRad_length]
  refine ⟨rfl, fun i hi => ?_⟩
  rcases idx_cases hi with hi | ⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩
  · rw [dig_head p hi, rad_head hi]
    have hr := p.r.isLt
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
    · exact Nat.zero_lt_one
    · exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (show p.r.toNat < 2 ^ 8 * 2 ^ 89 by rw [← Nat.pow_add]; exact hr)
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
  refine BitVec.eq_of_toNat_eq ((extract_eq _ _ _ p.stream.toNat fun k hk => ?_).trans (Nat.mod_eq_of_lt p.stream.isLt))
  rw [bits_encode p (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, BitVec.testBit_toNat]
theorem enc_spare {j : Nat} (h : j < 5) : (encodeSig p).getLsbD (OFF_STREAM + STREAM_BITS + j) = (p.chainLike (128 + j)).getLsbD 120 := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, -, -⟩ := offs
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
theorem enc_salt88 : (encodeSig p).getLsbD (OFF_STREAM + STREAM_BITS + 5) = p.r.getLsbD 88 := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, -, -⟩ := offs
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
theorem enc_carry {c : Nat} (h : c < 4) : ((encodeSig p).extractLsb' (OFF_CARRY + 104 * c) 104).toNat = p.carried c % 2 ^ 104 := by
  refine extract_eq _ _ _ _ fun k hk => ?_
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, -, -⟩ := offs
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show (OFF_CARRY + 104 * c + k - OFF_CARRY) / 104 = c by omega, show (OFF_CARRY + 104 * c + k - OFF_CARRY) % 104 = k by omega]
theorem enc_top : ((encodeSig p).extractLsb' OFF_TOP 80).toNat = p.authTopRem % 2 ^ 80 := by
  refine extract_eq _ _ _ _ fun k hk => ?_
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, -, -⟩ := offs
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
theorem enc_salt : ((encodeSig p).extractLsb' OFF_SALT 88).toNat = p.r.toNat % 2 ^ 88 := by
  refine extract_eq _ _ _ _ fun k hk => ?_
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, -, -⟩ := offs
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    Nat.add_sub_cancel_left, BitVec.testBit_toNat]
theorem enc_mid {i : Nat} (h : i < 128) : (encodeSig p).getLsbD (OFF_MID + i) = (p.chainLike i).getLsbD 120 := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, -, -⟩ := offs
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega), Nat.add_sub_cancel_left]
variable {p} in
theorem enc_small (h : Encodable p) : ((encodeSig p).extractLsb' OFF_SMALL (8 * SMALL_BYTES)).toNat = FracCodec.encode smallRad (smallDigits p) := by
  have hl := lt_of_lt_of_le (FracCodec.encode_lt (valid_smallDigits h)) smallRad_prod
  rw [extract_eq _ _ _ (FracCodec.encode smallRad (smallDigits p)) fun k hk => ?_, Nat.mod_eq_of_lt hl]
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, -, o9⟩ := offs
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), Nat.add_sub_cancel_left]

/-! ### Decoding -/

theorem dec_bit {i : Nat} (h : i ≤ N_CHAINS) : bitN (encodeSig p) (smallDigits p) i = (p.chainLike i).getLsbD 120 := by
  have h' : i ≤ 132 := h
  unfold bitN
  by_cases hi : i < 128
  · rw [if_pos hi, enc_mid p hi]
  · rw [if_neg hi, enc_spare p (by omega), show 128 + (i - 128) = i by omega]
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
    rw [saltN, enc_salt, enc_salt88, dig_head p (by decide), show (headDig p).getD 15 0 = p.r.toNat / 2 ^ 89 from rfl]
    have h88 : p.r.getLsbD 88 = ((p.r.toNat / 2 ^ 88) % 2 == 1) := by
      rw [← BitVec.testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
      cases Nat.mod_two_eq_zero_or_one (p.r.toNat / 2 ^ 88) with
      | inl h => rw [h]; rfl
      | inr h => rw [h]; rfl
    have heq : p.r.toNat % 2 ^ 88 + (if p.r.getLsbD 88 then 2 ^ 88 else 0) + p.r.toNat / 2 ^ 89 * 2 ^ 89 = p.r.toNat := by
      have hd : p.r.toNat / 2 ^ 89 = (p.r.toNat / 2 ^ 88) / 2 := by rw [Nat.div_div_eq_div_mul]; rfl
      have h2 : (2 ^ 89 : Nat) = 2 * 2 ^ 88 := by decide
      have hm := Nat.mod_add_div' p.r.toNat (2 ^ 88)
      have hm2 := Nat.mod_add_div' (p.r.toNat / 2 ^ 88) 2
      rw [h88, hd, h2]
      rcases Nat.mod_two_eq_zero_or_one (p.r.toNat / 2 ^ 88) with h | h
      · rw [h] at hm2 ⊢
        simp only [beq_iff_eq, zero_ne_one, ↓reduceIte, Nat.zero_add] at hm2 ⊢
        calc p.r.toNat % 2 ^ 88 + 0 + p.r.toNat / 2 ^ 88 / 2 * (2 * 2 ^ 88)
            = p.r.toNat % 2 ^ 88 + (p.r.toNat / 2 ^ 88 / 2 * 2) * 2 ^ 88 := by ring
          _ = p.r.toNat % 2 ^ 88 + (p.r.toNat / 2 ^ 88) * 2 ^ 88 := by rw [hm2]
          _ = p.r.toNat := hm
      · rw [h] at hm2 ⊢
        simp only [beq_self_eq_true, ↓reduceIte] at hm2 ⊢
        calc p.r.toNat % 2 ^ 88 + 2 ^ 88 + p.r.toNat / 2 ^ 88 / 2 * (2 * 2 ^ 88)
            = p.r.toNat % 2 ^ 88 + (1 + p.r.toNat / 2 ^ 88 / 2 * 2) * 2 ^ 88 := by ring
          _ = p.r.toNat % 2 ^ 88 + (p.r.toNat / 2 ^ 88) * 2 ^ 88 := by rw [hm2]
          _ = p.r.toNat := hm
    rw [heq]; exact BitVec.ofNat_toNat _ _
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
