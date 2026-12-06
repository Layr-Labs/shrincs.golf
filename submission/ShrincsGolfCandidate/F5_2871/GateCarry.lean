import ShrincsGolfCandidate.F5_2871.BgsCode

/-!
# `H_MSG` gate carry: 16 bits of the top tree's level-7 node ride in the gate

An accepted `H_MSG` answer has `(w0 >>> 37) < 1390 < 2 ^ 11`, so bits `48 .. 63` of `w0` (answer bits
`48 .. 63`) are zero in every accepted answer. The signer asks for these bits to equal the low 16 bits of
`auth[3][7].lo` instead (`hmsgAcceptX`, the old acceptance test on a relabelled answer), and the verifier
accepts the answer with these bits cleared (`hmsgAcceptW`), reads them (`gateRest`) and splices them into
`auth[3][7]` (`gateSplice`) before the top-layer climb. `decodeHMsg` never reads bits `37 .. 63` of `w0`,
so the decoded message digest of the relabelled answer is the decoded digest of the answer itself.
-/

namespace ShrincsGolfCandidate.F5_2871.GateCarry

open Requests BgsCode

/-- Width of the gate carry. -/
abbrev GATE_BITS : Nat := 16

/-- Bit offset of the carried field inside the 256-bit `H_MSG` answer (bits `48 .. 63` of `w0`). -/
abbrev GATE_OFF : Nat := 48

/-- The carried bits of an `H_MSG` answer. -/
def gateMask : BitVec 256 := BitVec.ofNat 256 ((2 ^ 16 - 1) * 2 ^ 48)

/-- The pattern that places a 16-bit target `t` on the carried bits. -/
def gatePat (t : Nat) : BitVec 256 := BitVec.ofNat 256 ((t % 2 ^ 16) * 2 ^ 48)

/-- The carried field of an `H_MSG` answer. -/
def gateRest (x : BitVec 256) : Nat := (x.extractLsb' 48 16).toNat

/-- Verifier-side (weak) acceptance: the old gate test on the answer with the carried bits cleared. -/
def hmsgAcceptW (x : BitVec 256) : Bool := hmsgAccept (x &&& ~~~gateMask)

/-- Signer-side acceptance for a target `t`: the old test on the relabelled answer `x ^^^ gatePat t`. -/
def hmsgAcceptX (t : Nat) (x : BitVec 256) : Bool := hmsgAccept (x ^^^ gatePat t)

/-! ### Node side: the carried field is the low 16 bits of `auth[3][7].lo` -/

/-- The 16-bit gate target carried by a node (`n.lo % 2^16`). -/
def gateTargetOf (n : NodeM) : Nat := n.1.toNat % 2 ^ 16

/-- Clear the carried bits of a node (the transmitted form of `auth[3][7]`). -/
def gateClear (n : NodeM) : NodeM := (n.1 &&& ~~~(BitVec.ofNat 64 (2 ^ 16 - 1)), n.2.1, n.2.2)

/-- Splice a 16-bit field back into a cleared node. -/
def gateSplice (n : NodeM) (t : Nat) : NodeM := (n.1 ||| BitVec.ofNat 64 (t % 2 ^ 16), n.2.1, n.2.2)

theorem gateRest_lt (x : BitVec 256) : gateRest x < 2 ^ 16 := (x.extractLsb' 48 16).isLt

theorem gateTargetOf_lt (n : NodeM) : gateTargetOf n < 2 ^ 16 := Nat.mod_lt _ (by decide)

/-! ### Bit-level facts -/

theorem getLsbD_gatePat (t i : Nat) :
    (gatePat t).getLsbD i = (decide (48 ≤ i ∧ i < 64) && (t % 2 ^ 16).testBit (i - 48)) := by
  unfold gatePat
  rw [BitVec.getLsbD_ofNat, Nat.testBit_mul_two_pow]
  by_cases h1 : 48 ≤ i
  · by_cases h2 : i < 64
    · simp [h1, h2, show i < 256 by omega]
    · have hz : (t % 2 ^ 16).testBit (i - 48) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ (by decide))
          (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hz]; simp
  · simp [h1]

theorem getLsbD_gateMask (i : Nat) : gateMask.getLsbD i = decide (48 ≤ i ∧ i < 64) := by
  unfold gateMask
  rw [BitVec.getLsbD_ofNat, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases h1 : 48 ≤ i <;> by_cases h2 : i < 64 <;> simp [h1, h2] <;> omega

theorem getLsbD_mask16 (i : Nat) :
    (BitVec.ofNat 64 (2 ^ 16 - 1)).getLsbD i = decide (i < 16) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases h : i < 16 <;> simp [h] <;> omega

/-- The carried field is zero exactly when the answer bits `48 .. 63` are zero. -/
theorem gateRest_eq_zero_iff (x : BitVec 256) :
    gateRest x = 0 ↔ ∀ i, 48 ≤ i → i < 64 → x.getLsbD i = false := by
  unfold gateRest
  constructor
  · intro h i h1 h2
    have hz : x.extractLsb' 48 16 = 0#16 := BitVec.eq_of_toNat_eq (by simpa using h)
    have hb := congrArg (fun y : BitVec 16 => y.getLsbD (i - 48)) hz
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero] at hb
    rw [show 48 + (i - 48) = i by omega] at hb
    simpa [show i - 48 < 16 by omega] using hb
  · intro h
    have hz : x.extractLsb' 48 16 = 0#16 := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero, hj, decide_true, Bool.true_and]
      exact h (48 + j) (by omega) (by omega)
    rw [hz]; rfl

theorem and_not_gateMask_eq_self {x : BitVec 256} (h : gateRest x = 0) : x &&& ~~~gateMask = x := by
  have hb := (gateRest_eq_zero_iff x).1 h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, getLsbD_gateMask]
  by_cases hm : 48 ≤ i ∧ i < 64
  · rw [hb i hm.1 hm.2]; simp
  · simp [hm, hi]

/-- Every accepted answer has the carried bits zero. -/
theorem gateRest_of_hmsgAccept {x : BitVec 256} (hx : hmsgAccept x = true) : gateRest x = 0 := by
  unfold hmsgAccept hmsgAcceptWords at hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
  have h0 := hx.1.1
  rw [BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
    Nat.shiftRight_eq_div_pow] at h0
  unfold gateRest
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hsplit : x.toNat / 2 ^ 48 % 2 ^ 16 = x.toNat % (2 ^ 48 * 2 ^ 16) / 2 ^ 48 :=
    (Nat.mod_mul_right_div_self _ _ _).symm
  rw [hsplit]
  have hlt : x.toNat % 2 ^ 64 < 2 ^ 48 := by
    have := (Nat.div_lt_iff_lt_mul (by positivity)).1 h0
    unfold BGS_GATE_LIM BGS_GATE_SHIFT at this
    omega
  exact Nat.div_eq_of_lt (by simpa using hlt)

/-- `hmsgAccept` only looks at the answer outside the carried bits once they are zero. -/
theorem hmsgAccept_iff_weak (x : BitVec 256) :
    hmsgAccept x = true ↔ hmsgAcceptW x = true ∧ gateRest x = 0 := by
  constructor
  · intro hx
    have h0 := gateRest_of_hmsgAccept hx
    refine ⟨?_, h0⟩
    unfold hmsgAcceptW
    rw [and_not_gateMask_eq_self h0]
    exact hx
  · rintro ⟨hw, h0⟩
    unfold hmsgAcceptW at hw
    rwa [and_not_gateMask_eq_self h0] at hw

theorem gateRest_xor_gatePat (x : BitVec 256) (t : Nat) :
    gateRest (x ^^^ gatePat t) = gateRest x ^^^ (t % 2 ^ 16) := by
  apply Nat.eq_of_testBit_eq
  intro j
  unfold gateRest
  rw [Nat.testBit_xor]
  change (BitVec.extractLsb' 48 16 (x ^^^ gatePat t)).getLsbD j =
    ((BitVec.extractLsb' 48 16 x).getLsbD j ^^ (t % 2 ^ 16).testBit j)
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, getLsbD_gatePat]
  by_cases hj : j < 16
  · simp [hj, show 48 ≤ 48 + j by omega, show 48 + j < 64 by omega]
  · have hz : (t % 2 ^ 16).testBit j = false := by
      rw [Nat.testBit_mod_two_pow]; simp [hj]
    rw [hz]; simp [hj]

theorem and_not_gateMask_xor_gatePat (x : BitVec 256) (t : Nat) :
    (x ^^^ gatePat t) &&& ~~~gateMask = x &&& ~~~gateMask := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, getLsbD_gatePat,
    getLsbD_gateMask]
  by_cases hm : 48 ≤ i ∧ i < 64
  · simp [hm]
  · simp [hm]

private theorem nat_xor_eq_zero {a b : Nat} (h : a ^^^ b = 0) : a = b := by
  calc a = a ^^^ (b ^^^ b) := by rw [Nat.xor_self, Nat.xor_zero]
    _ = (a ^^^ b) ^^^ b := (Nat.xor_assoc a b b).symm
    _ = b := by rw [h, Nat.zero_xor]

/-- The signer's acceptance at target `t` is exactly "weak acceptance and the carried field is `t`". -/
theorem hmsgAcceptX_iff (t : Nat) (x : BitVec 256) :
    hmsgAcceptX t x = true ↔ hmsgAcceptW x = true ∧ gateRest x = t % 2 ^ 16 := by
  unfold hmsgAcceptX
  rw [hmsgAccept_iff_weak]
  have hW : hmsgAcceptW (x ^^^ gatePat t) = hmsgAcceptW x := by
    unfold hmsgAcceptW; rw [and_not_gateMask_xor_gatePat]
  rw [hW, gateRest_xor_gatePat]
  constructor
  · rintro ⟨hw, h0⟩; exact ⟨hw, nat_xor_eq_zero h0⟩
  · rintro ⟨hw, h0⟩; exact ⟨hw, by rw [h0, Nat.xor_self]⟩

/-- `decodeHMsg` reads `w0` only modulo `2 ^ 37`, and the other three words in full. -/
theorem decodeHMsg_congr {x y : BitVec 256}
    (h0 : ∀ i, i < 37 → x.getLsbD i = y.getLsbD i)
    (h1 : ∀ i, 64 ≤ i → x.getLsbD i = y.getLsbD i) :
    decodeHMsg x = decodeHMsg y := by
  have hw (s : Nat) (hs : 64 ≤ s) : x.extractLsb' s 64 = y.extractLsb' s 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
    exact h1 (s + j) (by omega)
  have hpos : (x.extractLsb' 0 64).toNat % BGS_POS = (y.extractLsb' 0 64).toNat % BGS_POS := by
    apply Nat.eq_of_testBit_eq
    intro j
    unfold BGS_POS
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hj : j < 37
    · change (decide (j < 37) && (x.extractLsb' 0 64).getLsbD j) =
        (decide (j < 37) && (y.extractLsb' 0 64).getLsbD j)
      simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, show j < 64 by omega, decide_true,
        Bool.true_and, hj]
      exact h0 j hj
    · simp [hj]
  unfold decodeHMsg decodeHMsgWords
  rw [hw 64 le_rfl, hw 128 (by omega), hw 192 (by omega)]
  simp only [hpos]

/-- The decoded digest ignores the carried bits. -/
theorem decodeHMsg_xor_gatePat (x : BitVec 256) (t : Nat) :
    decodeHMsg (x ^^^ gatePat t) = decodeHMsg x := by
  apply decodeHMsg_congr
  · intro i hi
    rw [BitVec.getLsbD_xor, getLsbD_gatePat]
    simp [show ¬ (48 ≤ i ∧ i < 64) by omega]
  · intro i hi
    rw [BitVec.getLsbD_xor, getLsbD_gatePat]
    simp [show ¬ (48 ≤ i ∧ i < 64) by omega]

theorem decodeHMsg_and_not_gateMask (x : BitVec 256) :
    decodeHMsg (x &&& ~~~gateMask) = decodeHMsg x := by
  apply decodeHMsg_congr
  · intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, getLsbD_gateMask]
    simp [show ¬ (48 ≤ i ∧ i < 64) by omega, show i < 256 by omega]
  · intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, getLsbD_gateMask]
    by_cases hx : i < 256
    · simp [show ¬ (48 ≤ i ∧ i < 64) by omega, hx]
    · simp [hx, BitVec.getLsbD_of_ge x i (by omega)]

theorem gatePat_xor_gatePat (x : BitVec 256) (t : Nat) :
    x ^^^ gatePat t ^^^ gatePat t = x := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Xor with the gate pattern of `t`, as an involution of the answers. -/
def gateXorEquiv (t : Nat) : BitVec 256 ≃ BitVec 256 where
  toFun x := x ^^^ gatePat t
  invFun x := x ^^^ gatePat t
  left_inv x := gatePat_xor_gatePat x t
  right_inv x := gatePat_xor_gatePat x t

/-- The relabelling keeps the acceptance count: for every target exactly `HMSG_ACCEPT_COUNT` answers. -/
theorem card_hmsgAcceptX (t : Nat) :
    (Finset.univ.filter (fun x : BitVec 256 => hmsgAcceptX t x = true)).card = HMSG_ACCEPT_COUNT := by
  rw [← card_hmsgAccept]
  apply Finset.card_equiv (gateXorEquiv t)
  intro x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- ... and every decoded digest keeps its fiber, for a target that may depend on the digest. -/
theorem card_hmsgAcceptX_fiber (tgt : HMsgDecoded → Nat) (d : HMsgDecoded) :
    (Finset.univ.filter (fun x : BitVec 256 =>
      hmsgAcceptX (tgt (decodeHMsg x)) x = true ∧ decodeHMsg x = d)).card = HMSG_FIBER_SIZE := by
  rw [← card_hmsgAccept_fiber d]
  apply Finset.card_equiv (gateXorEquiv (tgt d))
  intro x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, gateXorEquiv, Equiv.coe_fn_mk,
    decodeHMsg_xor_gatePat]
  constructor
  · rintro ⟨ha, hd⟩
    subst hd
    exact ⟨ha, rfl⟩
  · rintro ⟨ha, hd⟩
    subst hd
    exact ⟨ha, rfl⟩

/-! ### Node side -/

private theorem testBit_target (n : NodeM) (j : Nat) :
    (gateTargetOf n).testBit j = (decide (j < 16) && n.1.getLsbD j) := by
  unfold gateTargetOf
  rw [Nat.testBit_mod_two_pow]
  rfl

private theorem low_bits_of_target_zero {n : NodeM} (h : gateTargetOf n = 0) (j : Nat) (hj : j < 16) :
    n.1.getLsbD j = false := by
  have := testBit_target n j
  rw [h, Nat.zero_testBit] at this
  simpa [hj] using this.symm

theorem gateTargetOf_gateClear (n : NodeM) : gateTargetOf (gateClear n) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_target, Nat.zero_testBit]
  unfold gateClear
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not]
  rw [getLsbD_mask16]
  by_cases hj : j < 16 <;> simp [hj]

theorem gateSplice_gateClear (n : NodeM) : gateSplice (gateClear n) (gateTargetOf n) = n := by
  obtain ⟨a, b, c⟩ := n
  unfold gateSplice gateClear
  simp only [Prod.mk.injEq, and_true]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not]
  rw [getLsbD_mask16, BitVec.getLsbD_ofNat]
  have hm : (gateTargetOf (a, b, c) % 2 ^ 16).testBit i = (decide (i < 16) && a.getLsbD i) := by
    rw [Nat.mod_eq_of_lt (gateTargetOf_lt _), testBit_target]
  rw [hm]
  cases a.getLsbD i <;> by_cases hj : i < 16 <;> simp [hj, hi]

theorem gateClear_of_target_zero {n : NodeM} (h : gateTargetOf n = 0) : gateClear n = n := by
  obtain ⟨a, b, c⟩ := n
  unfold gateClear
  simp only [Prod.mk.injEq, and_true]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not]
  rw [getLsbD_mask16]
  by_cases hj : i < 16
  · have := low_bits_of_target_zero h i hj
    simp only at this
    rw [this]; simp
  · simp [hj, hi]

theorem gateTargetOf_gateSplice {n : NodeM} (h : gateTargetOf n = 0) (t : Nat) :
    gateTargetOf (gateSplice n t) = t % 2 ^ 16 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_target, Nat.testBit_mod_two_pow]
  unfold gateSplice
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow]
  by_cases hj : j < 16
  · have := low_bits_of_target_zero h j hj
    rw [this]; simp [hj, show j < 64 by omega]
  · simp [hj]

theorem gateClear_gateSplice {n : NodeM} (h : gateTargetOf n = 0) (t : Nat) :
    gateClear (gateSplice n t) = n := by
  obtain ⟨a, b, c⟩ := n
  unfold gateClear gateSplice
  simp only [Prod.mk.injEq, and_true]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not]
  rw [getLsbD_mask16, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow]
  by_cases hj : i < 16
  · have := low_bits_of_target_zero h i hj
    simp only at this
    rw [this]; simp [hj]
  · simp [hj, hi]

end ShrincsGolfCandidate.F5_2871.GateCarry
