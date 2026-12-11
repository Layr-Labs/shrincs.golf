import ShrincsGolfCandidate.S2795.Codec
import Mathlib.Data.List.GetD

/-! # Signature bytes and parsed signatures correspond one to one (`CodecProof.lean`). Lane `codec`. -/

namespace ShrincsGolfCandidate.S2795

namespace CodecBits

/-! ### Bits -/

theorem getLsbD_ofBits : ∀ (n : Nat) (f : Nat → Bool) (k : Nat), (ofBits n f).getLsbD k = (decide (k < n) && f k)
  | 0, f, k => by simp [ofBits]
  | n + 1, f, k => by
    rw [ofBits, BitVec.getLsbD_cons, getLsbD_ofBits n f k]
    by_cases h : k = n
    · subst h; simp
    · rw [if_neg h]
      congr 1
      exact decide_eq_decide.2 (by omega)

theorem extract_eq {n : Nat} (v : BitVec n) (s w x : Nat) (h : ∀ k < w, v.getLsbD (s + k) = x.testBit k) : (v.extractLsb' s w).toNat = x % 2 ^ w := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [BitVec.testBit_toNat, BitVec.getLsbD_extractLsb', Nat.testBit_mod_two_pow]
  by_cases hk : k < w
  · rw [h k hk]
  · simp [hk]

theorem testBit_extract {n : Nat} (v : BitVec n) (s : Nat) {w k : Nat} (h : k < w) : (v.extractLsb' s w).toNat.testBit k = v.getLsbD (s + k) := by
  rw [BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']; simp [h]

theorem testBit_low {w k lo x : Nat} (hk : k < w) (h : x % 2 ^ w = lo) : x.testBit k = lo.testBit k := by
  rw [← h, Nat.testBit_mod_two_pow]; simp [hk]

/-- A 129-bit value from its low 120 bits, bit 120 and the rest. -/
theorem split_chain (x : Node) : x.toNat % 2 ^ 120 + (if x.getLsbD 120 then 2 ^ 120 else 0) + x.toNat / 2 ^ 121 * 2 ^ 121 = x.toNat := by
  rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  split_ifs <;> omega

theorem join_chain {lo hi : Nat} (b : Bool) (hl : lo < 2 ^ 120) (hh : hi < 2 ^ 8) :
    (BitVec.ofNat 129 (lo + (if b then 2 ^ 120 else 0) + hi * 2 ^ 121)).toNat = lo + (if b then 2 ^ 120 else 0) + hi * 2 ^ 121 ∧
    (BitVec.ofNat 129 (lo + (if b then 2 ^ 120 else 0) + hi * 2 ^ 121)).toNat % 2 ^ 120 = lo ∧
    (BitVec.ofNat 129 (lo + (if b then 2 ^ 120 else 0) + hi * 2 ^ 121)).toNat / 2 ^ 121 = hi ∧
    (BitVec.ofNat 129 (lo + (if b then 2 ^ 120 else 0) + hi * 2 ^ 121)).getLsbD 120 = b := by
  have e : (BitVec.ofNat 129 (lo + (if b then 2 ^ 120 else 0) + hi * 2 ^ 121)).toNat = lo + (if b then 2 ^ 120 else 0) + hi * 2 ^ 121 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; split_ifs <;> omega
  rw [← BitVec.testBit_toNat, e, Nat.testBit_eq_decide_div_mod_eq]
  clear e
  refine ⟨rfl, ?_⟩
  cases b
  · simp only [Bool.false_eq_true, if_false, decide_eq_false_iff_not]; omega
  · simp only [if_true, decide_eq_true_eq]; omega

/-- A value below `2 ^ n` from its low `w` bits and the rest. -/
theorem join_low {n w lo hi R : Nat} (hl : lo < 2 ^ w) (hh : hi < R) (hR : R * 2 ^ w ≤ 2 ^ n) :
    lo + hi * 2 ^ w < R * 2 ^ w ∧ (BitVec.ofNat n (lo + hi * 2 ^ w)).toNat = lo + hi * 2 ^ w ∧
      (lo + hi * 2 ^ w) % 2 ^ w = lo ∧ (lo + hi * 2 ^ w) / 2 ^ w = hi := by
  have h : lo + hi * 2 ^ w < R * 2 ^ w := calc
    _ < (hi + 1) * 2 ^ w := by rw [Nat.succ_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ hh
  exact ⟨h, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl],
    by rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt hl, Nat.zero_add]⟩

/-- Five bits as a number. -/
def five (f : Nat → Bool) : Nat := ((List.range 5).map fun k => if f k then 2 ^ k else 0).sum
theorem five_eq (f : Nat → Bool) : five f = (if f 0 then 1 else 0) + ((if f 1 then 2 else 0) + ((if f 2 then 4 else 0) + ((if f 3 then 8 else 0) +
    (if f 4 then 16 else 0)))) := rfl
theorem five_spec (f : Nat → Bool) : five f < 2 ^ 5 ∧ ∀ k < 5, (five f).testBit k = f k := by
  rw [five_eq]
  have h : ∀ a b c d e : Bool, let x := (if a then 1 else 0) + ((if b then 2 else 0) + ((if c then 4 else 0) + ((if d then 8 else 0) + (if e then 16 else 0))))
      x < 2 ^ 5 ∧ x.testBit 0 = a ∧ x.testBit 1 = b ∧ x.testBit 2 = c ∧ x.testBit 3 = d ∧ x.testBit 4 = e := by decide +kernel
  obtain ⟨h, h0, h1, h2, h3, h4⟩ := h (f 0) (f 1) (f 2) (f 3) (f 4)
  refine ⟨h, fun k hk => ?_⟩
  interval_cases k <;> assumption
theorem five_testBit {x : Nat} (h : x < 2 ^ 5) : five (fun k => x.testBit k) = x := by
  have : ∀ x < 32, five (fun k => x.testBit k) = x := by decide +kernel
  exact this x h

/-! ### Lists in three parts -/

theorem getD_A {A B C : List Nat} {i : Nat} (h : i < A.length) : (A ++ B ++ C).getD i 0 = A.getD i 0 := by
  rw [List.append_assoc, List.getD_append _ _ _ _ h]
theorem getD_B {A C : List Nat} {a n i : Nat} {f : Nat → Nat} (ha : A.length = a) (h : i < n) :
    (A ++ (List.range n).map f ++ C).getD (a + i) 0 = f i := by
  subst ha
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega), List.getD_append _ _ _ _ (by simpa using h)]
  simp [h]
theorem getD_C {A : List Nat} {a n m j : Nat} {f g : Nat → Nat} (ha : A.length = a) (h : j < m) :
    (A ++ (List.range n).map f ++ (List.range m).map g).getD (a + n + j) 0 = g j := by
  subst ha
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp [h]

theorem ext_getD {u v : List Nat} {n : Nat} (hu : u.length = n) (hv : v.length = n) (h : ∀ i < n, u.getD i 0 = v.getD i 0) : u = v := by
  apply List.ext_getElem (hu.trans hv.symm)
  intro i h1 h2
  have := h i (by omega)
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

/-! ### Digits of the mixed-radix part -/

theorem offs : OFF_CARRY = 20280 ∧ OFF_SALT = 20800 ∧ OFF_MID = 20888 ∧ OFF_SMALL = 21016 ∧ 8 * S_BYTES = 22320 ∧ 8 * SMALL_BYTES = 1304 := by decide

def headDig (p : ParsedSig) : List Nat :=
  [p.ctr 0, p.ctr 1, p.ctr 2, p.ctr 3, p.authTopRem / 2 ^ 104,
   p.auth0Rem 0 / 2 ^ 104, p.auth0Rem 1 / 2 ^ 104, p.auth0Rem 2 / 2 ^ 104, p.auth0Rem 3 / 2 ^ 104,
   five (fun k => (p.chainLike (128 + k)).getLsbD 120), p.r.toNat / 2 ^ 88, p.guard.toNat / 2 ^ 121]
def headRad : List Nat := [htMaxCtr 0, htMaxCtr 1, htMaxCtr 2, htMaxCtr 3, AUTH_TOP_HI_RADIX,
   htAuth0HiRadix 0, htAuth0HiRadix 1, htAuth0HiRadix 2, htAuth0HiRadix 3, 2 ^ 5, 2 ^ 9, HI_1]

theorem smallDigits_eq (p : ParsedSig) : smallDigits p = headDig p ++ (List.range N_CHAINS).map (fun i => (p.chainLike (1 + i)).toNat / 2 ^ 121)
  ++ (List.range N_MERKLE).map fun j => (p.node j).toNat / 2 ^ 120 := rfl
theorem smallRad_eq : smallRad = headRad ++ (List.range N_CHAINS).map (fun _ => HI_A) ++ (List.range N_MERKLE).map fun j => mHi (wireMerkleExtra j) := by
  rw [List.map_const', List.length_range]; rfl

theorem smallDigits_length (p : ParsedSig) : (smallDigits p).length = 180 := by
  rw [smallDigits_eq, List.length_append, List.length_append, List.length_map, List.length_map, List.length_range, List.length_range]; rfl

theorem dig_head (p : ParsedSig) {i : Nat} (h : i < 12) : (smallDigits p).getD i 0 = (headDig p).getD i 0 := by
  rw [smallDigits_eq, getD_A (by exact h)]
theorem dig_chain (p : ParsedSig) {i : Nat} (h : i ≤ N_CHAINS) : (smallDigits p).getD (11 + i) 0 = (p.chainLike i).toNat / 2 ^ 121 := by
  rcases i with _ | i
  · rw [dig_head p (by decide)]; rfl
  · rw [smallDigits_eq, show 11 + (i + 1) = 12 + i by omega, getD_B (a := 12) rfl (by omega), Nat.add_comm]
theorem dig_node (p : ParsedSig) {j : Nat} (h : j < N_MERKLE) : (smallDigits p).getD (12 + N_CHAINS + j) 0 = (p.node j).toNat / 2 ^ 120 := by
  rw [smallDigits_eq, getD_C (a := 12) rfl h]

theorem rad_head {i : Nat} (h : i < 12) : smallRad.getD i 0 = headRad.getD i 0 := by rw [smallRad_eq, getD_A (by exact h)]
theorem rad_chain {i : Nat} (h : i < N_CHAINS) : smallRad.getD (12 + i) 0 = HI_A := by rw [smallRad_eq, getD_B (a := 12) rfl h]
theorem rad_node {j : Nat} (h : j < N_MERKLE) : smallRad.getD (12 + N_CHAINS + j) 0 = mHi (wireMerkleExtra j) := by
  rw [smallRad_eq, getD_C (a := 12) rfl h]

/-- Index into the three parts. -/
theorem idx_cases {i : Nat} (h : i < 180) : i < 12 ∨ (∃ k < N_CHAINS, i = 12 + k) ∨ ∃ j < N_MERKLE, i = 12 + N_CHAINS + j := by
  by_cases h1 : i < 12
  · exact .inl h1
  · by_cases h2 : i < 144
    · exact .inr (.inl ⟨i - 12, by show _ < 132; omega, by omega⟩)
    · exact .inr (.inr ⟨i - 144, by show _ < 36; omega, by show i = 12 + 132 + _; omega⟩)

theorem chainLike_succ (p : ParsedSig) (i : Fin N_CHAINS) : p.chainLike (1 + i.val) = p.chains i := by
  have h : 1 + i.val - 1 = i.val := by omega
  simp [ParsedSig.chainLike, h]
theorem node_val (p : ParsedSig) (j : Fin N_MERKLE) : p.node j.val = p.merkle j := dif_pos j.isLt
theorem carried_succ (p : ParsedSig) (l : Fin 4) : p.carried (l.val + 1) = p.auth0Rem l := by simp [ParsedSig.carried]

theorem valid_smallDigits {p : ParsedSig} (h : Encodable p) : FracCodec.valid smallRad (smallDigits p) = true := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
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
    · exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 h2
    · exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (h3 0)
    · exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (h3 1)
    · exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (h3 2)
    · exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (h3 3)
    · exact (five_spec fun k => (p.chainLike (128 + k)).getLsbD 120).1
    · exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (show p.r.toNat < 2 ^ 9 * 2 ^ 88 by rw [← Nat.pow_add]; exact hr)
    · exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 h4
  · rw [show 12 + k = 11 + (1 + k) by omega, dig_chain p (by omega), show 11 + (1 + k) = 12 + k by omega, rad_chain hk, chainLike_succ p ⟨k, hk⟩]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (h5 _)
  · rw [dig_node p hj, rad_node hj, node_val p ⟨j, hj⟩]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (h6 ⟨j, hj⟩)

/-! ### Fields of an encoded signature -/

/-- Slot `i` of the first region. -/
def slotOf (p : ParsedSig) (i : Nat) : Node := if i < 1 + N_CHAINS then p.chainLike i else p.node (i - (1 + N_CHAINS))

theorem bits_encode (p : ParsedSig) {k : Nat} (h : k < 22320) : (encodeSig p).getLsbD k =
    if k < OFF_CARRY then (slotOf p (k / 120)).getLsbD (k % 120)
    else if k < OFF_SALT then (p.carried ((k - OFF_CARRY) / 104)).testBit ((k - OFF_CARRY) % 104)
    else if k < OFF_MID then p.r.getLsbD (k - OFF_SALT)
    else if k < OFF_SMALL then (p.chainLike (k - OFF_MID)).getLsbD 120
    else (FracCodec.encode smallRad (smallDigits p)).testBit (k - OFF_SMALL) := by
  rw [encodeSig, getLsbD_ofBits, decide_eq_true (by rw [offs.2.2.2.2.1]; exact h), Bool.true_and]
  rfl

theorem enc_lo (p : ParsedSig) {i : Nat} (h : i < 169) : ((encodeSig p).extractLsb' (120 * i) 120).toNat = (slotOf p i).toNat % 2 ^ 120 := by
  refine extract_eq _ _ _ _ fun k hk => ?_
  rw [bits_encode p (by omega), if_pos (by rw [offs.1]; omega), show (120 * i + k) / 120 = i by omega, show (120 * i + k) % 120 = k by omega,
    BitVec.testBit_toNat]

theorem enc_carry (p : ParsedSig) {c : Nat} (h : c < 5) : ((encodeSig p).extractLsb' (OFF_CARRY + 104 * c) 104).toNat = p.carried c % 2 ^ 104 := by
  refine extract_eq _ _ _ _ fun k hk => ?_
  obtain ⟨o1, o2, o3, o4, -, -⟩ := offs
  rw [bits_encode p (by omega), if_neg (by omega), if_pos (by omega), show (OFF_CARRY + 104 * c + k - OFF_CARRY) / 104 = c by omega,
    show (OFF_CARRY + 104 * c + k - OFF_CARRY) % 104 = k by omega]

theorem enc_salt (p : ParsedSig) : ((encodeSig p).extractLsb' OFF_SALT 88).toNat = p.r.toNat % 2 ^ 88 := by
  refine extract_eq _ _ _ _ fun k hk => ?_
  obtain ⟨o1, o2, o3, o4, -, -⟩ := offs
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show OFF_SALT + k - OFF_SALT = k by omega,
    BitVec.testBit_toNat]

theorem enc_mid (p : ParsedSig) {i : Nat} (h : i < 128) : (encodeSig p).getLsbD (OFF_MID + i) = (p.chainLike i).getLsbD 120 := by
  obtain ⟨o1, o2, o3, o4, -, -⟩ := offs
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show OFF_MID + i - OFF_MID = i by omega]

theorem enc_small {p : ParsedSig} (h : Encodable p) :
    ((encodeSig p).extractLsb' OFF_SMALL (8 * SMALL_BYTES)).toNat = FracCodec.encode smallRad (smallDigits p) := by
  have hl := lt_of_lt_of_le (FracCodec.encode_lt (valid_smallDigits h)) smallRad_prod
  rw [extract_eq _ _ _ (FracCodec.encode smallRad (smallDigits p)) fun k hk => ?_, Nat.mod_eq_of_lt hl]
  obtain ⟨o1, o2, o3, o4, -, o6⟩ := offs
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show OFF_SMALL + k - OFF_SMALL = k by omega]

/-! ### The decoder in named pieces -/

def loN (raw : Sig) (i : Nat) : Nat := (raw.extractLsb' (120 * i) 120).toNat
def carryN (raw : Sig) (ds : List Nat) (c : Nat) : Nat := (raw.extractLsb' (OFF_CARRY + 104 * c) 104).toNat + ds.getD (4 + c) 0 * 2 ^ 104
def bitN (raw : Sig) (ds : List Nat) (i : Nat) : Bool := if i < 128 then raw.getLsbD (OFF_MID + i) else (ds.getD 9 0).testBit (i - 128)
def chainN (raw : Sig) (ds : List Nat) (i : Nat) : Node :=
  BitVec.ofNat 129 (loN raw i + (if bitN raw ds i then 2 ^ 120 else 0) + ds.getD (11 + i) 0 * 2 ^ 121)
def nodeN (raw : Sig) (ds : List Nat) (j : Nat) : Node := BitVec.ofNat 129 (loN raw (1 + N_CHAINS + j) + ds.getD (12 + N_CHAINS + j) 0 * 2 ^ 120)
def saltN (raw : Sig) (ds : List Nat) : RVal := BitVec.ofNat R_BITS ((raw.extractLsb' OFF_SALT 88).toNat + ds.getD 10 0 * 2 ^ 88)

def asm (raw : Sig) (ds : List Nat) : ParsedSig where
  r := saltN raw ds
  ctr l := ds.getD l.val 0
  authTopRem := carryN raw ds 0
  auth0Rem l := carryN raw ds (l.val + 1)
  guard := chainN raw ds 0
  chains i := chainN raw ds (1 + i.val)
  merkle j := nodeN raw ds j.val

theorem decodeSig_eq (raw : Sig) :
    decodeSig raw = (FracCodec.decodeChecked smallRad (raw.extractLsb' OFF_SMALL (8 * SMALL_BYTES)).toNat).map (asm raw) := by
  unfold decodeSig
  cases FracCodec.decodeChecked smallRad (raw.extractLsb' OFF_SMALL (8 * SMALL_BYTES)).toNat <;> rfl

/-! ### Decoding an encoded signature -/

theorem dec_bit (p : ParsedSig) {i : Nat} (h : i ≤ N_CHAINS) : bitN (encodeSig p) (smallDigits p) i = (p.chainLike i).getLsbD 120 := by
  have h' : i ≤ 132 := h
  unfold bitN
  by_cases hi : i < 128
  · rw [if_pos hi, enc_mid p hi]
  · rw [if_neg hi, dig_head p (by decide)]
    refine ((five_spec fun k => (p.chainLike (128 + k)).getLsbD 120).2 (i - 128) (by omega)).trans ?_
    rw [show 128 + (i - 128) = i by omega]

theorem dec_chain (p : ParsedSig) {i : Nat} (h : i ≤ N_CHAINS) : chainN (encodeSig p) (smallDigits p) i = p.chainLike i := by
  have h' : i ≤ 132 := h
  rw [chainN, dec_bit p h, dig_chain p h, loN, enc_lo p (by omega), slotOf, if_pos (by omega), split_chain]
  exact BitVec.ofNat_toNat _ _

theorem dec_node (p : ParsedSig) (j : Fin N_MERKLE) : nodeN (encodeSig p) (smallDigits p) j.val = p.merkle j := by
  have h' : j.val < 36 := j.isLt
  rw [nodeN, dig_node p j.isLt, loN, enc_lo p (by show 1 + 132 + _ < _; omega), slotOf, if_neg (by omega), Nat.add_sub_cancel_left,
    Nat.mod_add_div', node_val]
  exact BitVec.ofNat_toNat _ _

theorem dec_carry (p : ParsedSig) {c : Nat} (h : c < 5) : carryN (encodeSig p) (smallDigits p) c = p.carried c := by
  rw [carryN, enc_carry p h, dig_head p (by omega), show (headDig p).getD (4 + c) 0 = p.carried c / 2 ^ 104 by interval_cases c <;> rfl,
    Nat.mod_add_div']

theorem asm_encode (p : ParsedSig) : asm (encodeSig p) (smallDigits p) = p := by
  have e1 : saltN (encodeSig p) (smallDigits p) = p.r := by
    rw [saltN, enc_salt, dig_head p (by decide), show (headDig p).getD 10 0 = p.r.toNat / 2 ^ 88 from rfl, Nat.mod_add_div']
    exact BitVec.ofNat_toNat _ _
  have e2 : (fun l : Fin 4 => (smallDigits p).getD l.val 0) = p.ctr := by
    funext l; rw [dig_head p (by omega)]; fin_cases l <;> rfl
  have e3 : (fun l : Fin 4 => carryN (encodeSig p) (smallDigits p) (l.val + 1)) = p.auth0Rem := by
    funext l; rw [dec_carry p (by omega), carried_succ]
  have e4 : (fun i : Fin N_CHAINS => chainN (encodeSig p) (smallDigits p) (1 + i.val)) = p.chains := by
    funext i; rw [dec_chain p (by omega), chainLike_succ]
  have e5 : (fun j : Fin N_MERKLE => nodeN (encodeSig p) (smallDigits p) j.val) = p.merkle := funext (dec_node p)
  rw [asm, e1, e2, e3, e4, e5, dec_carry p (by decide), dec_chain p (by decide)]
  rfl

/-! ### Encoding a decoded signature -/

section
variable {raw : Sig} {ds : List Nat} (hv : FracCodec.valid smallRad ds = true)
include hv

theorem ds_lt {i : Nat} (h : i < 180) : ds.getD i 0 < smallRad.getD i 0 := by
  obtain ⟨hl, hi⟩ := (FracCodec.valid_iff_getD _ _).1 hv
  exact hi i (by rw [hl, smallRad_length]; exact h)

theorem ds_head {i : Nat} (h : i < 12) : ds.getD i 0 < headRad.getD i 0 := by
  have := ds_lt hv (i := i) (by omega); rwa [rad_head h] at this

theorem ds_chain {i : Nat} (h : i ≤ N_CHAINS) : ds.getD (11 + i) 0 < if i = 0 then HI_1 else HI_A := by
  have h' : i ≤ 132 := h
  rcases i with _ | i
  · exact ds_head hv (i := 11) (by decide)
  · have := ds_lt hv (i := 12 + i) (by omega)
    rwa [rad_chain (by omega), show 12 + i = 11 + (i + 1) by omega] at this

theorem ds_node {j : Nat} (h : j < N_MERKLE) : ds.getD (12 + N_CHAINS + j) 0 < mHi (wireMerkleExtra j) := by
  have h' : j < 36 := h
  have := ds_lt hv (i := 12 + N_CHAINS + j) (by show 12 + 132 + j < 180; omega)
  rwa [rad_node h] at this

theorem chainN_spec {i : Nat} (h : i ≤ N_CHAINS) :
    (chainN raw ds i).toNat = loN raw i + (if bitN raw ds i then 2 ^ 120 else 0) + ds.getD (11 + i) 0 * 2 ^ 121 ∧
      (chainN raw ds i).toNat % 2 ^ 120 = loN raw i ∧ (chainN raw ds i).toNat / 2 ^ 121 = ds.getD (11 + i) 0 ∧
      (chainN raw ds i).getLsbD 120 = bitN raw ds i :=
  join_chain _ (raw.extractLsb' (120 * i) 120).isLt (lt_trans (ds_chain hv h) (by split_ifs <;> decide))

theorem nodeN_spec {j : Nat} (h : j < N_MERKLE) : InMerkle (wireMerkleExtra j) (nodeN raw ds j) ∧
    (nodeN raw ds j).toNat % 2 ^ 120 = loN raw (1 + N_CHAINS + j) ∧ (nodeN raw ds j).toNat / 2 ^ 120 = ds.getD (12 + N_CHAINS + j) 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := join_low (n := 129) (raw.extractLsb' (120 * (1 + N_CHAINS + j)) 120).isLt (ds_node hv h)
    (le_trans (merkleRadix_lt _).le (Nat.pow_le_pow_right (by decide) (by decide)))
  unfold InMerkle
  have e : (nodeN raw ds j).toNat = _ := h2
  rw [e]
  exact ⟨h1, h3, h4⟩

theorem carryN_spec {c : Nat} (h : c < 5) : carryN raw ds c < headRad.getD (4 + c) 0 * 2 ^ 104 ∧
    carryN raw ds c % 2 ^ 104 = (raw.extractLsb' (OFF_CARRY + 104 * c) 104).toNat ∧ carryN raw ds c / 2 ^ 104 = ds.getD (4 + c) 0 := by
  obtain ⟨h1, -, h3, h4⟩ := join_low (n := 112) (raw.extractLsb' (OFF_CARRY + 104 * c) 104).isLt (ds_head hv (i := 4 + c) (by omega))
    (by interval_cases c <;> decide +kernel)
  exact ⟨h1, h3, h4⟩

theorem saltN_spec : (saltN raw ds).toNat % 2 ^ 88 = (raw.extractLsb' OFF_SALT 88).toNat ∧ (saltN raw ds).toNat / 2 ^ 88 = ds.getD 10 0 := by
  obtain ⟨-, h2, h3, h4⟩ := join_low (n := 97) (raw.extractLsb' OFF_SALT 88).isLt (ds_head hv (i := 10) (by decide)) (by decide +kernel)
  have e : (saltN raw ds).toNat = _ := h2
  rw [e]
  exact ⟨h3, h4⟩

omit hv in
theorem asm_chainLike {i : Nat} (h : i ≤ N_CHAINS) : (asm raw ds).chainLike i = chainN raw ds i := by
  rcases i with _ | i
  · rfl
  · rw [Nat.add_comm i 1]; exact chainLike_succ (asm raw ds) ⟨i, h⟩
omit hv in
theorem asm_node {j : Nat} (h : j < N_MERKLE) : (asm raw ds).node j = nodeN raw ds j := node_val (asm raw ds) ⟨j, h⟩
omit hv in
theorem asm_carried {c : Nat} (h : c < 5) : (asm raw ds).carried c = carryN raw ds c := by
  rcases c with _ | c
  · rfl
  · exact carried_succ (asm raw ds) ⟨c, by omega⟩

theorem encodable_asm : Encodable (asm raw ds) := by
  refine ⟨fun l => ?_, (carryN_spec hv (c := 0) (by decide)).1, fun l => ?_, ?_, fun i => ?_, fun j => (nodeN_spec hv j.isLt).1⟩
  · have := ds_head hv (i := l.val) (by omega)
    fin_cases l <;> exact this
  · have := (carryN_spec hv (raw := raw) (c := l.val + 1) (by omega)).1
    fin_cases l <;> exact this
  · have h := ds_chain hv (i := 0) (by decide)
    have := (chainN_spec hv (raw := raw) (i := 0) (by decide)).2.2.1
    rw [← this] at h
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).1 h
  · have h := ds_chain hv (i := 1 + i.val) (by omega)
    have := (chainN_spec hv (raw := raw) (i := 1 + i.val) (by omega)).2.2.1
    rw [← this, if_neg (by omega)] at h
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).1 h

theorem smallDigits_asm : smallDigits (asm raw ds) = ds := by
  refine ext_getD (smallDigits_length _) ((FracCodec.valid_length hv).trans smallRad_length) fun i hi => ?_
  rcases idx_cases hi with hi | ⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩
  · rw [dig_head _ hi]
    interval_cases i <;> simp only [headDig, List.getD_cons_succ, List.getD_cons_zero]
    · rfl
    · rfl
    · rfl
    · rfl
    · exact (carryN_spec hv (c := 0) (by decide)).2.2
    · exact (carryN_spec hv (c := 1) (by decide)).2.2
    · exact (carryN_spec hv (c := 2) (by decide)).2.2
    · exact (carryN_spec hv (c := 3) (by decide)).2.2
    · exact (carryN_spec hv (c := 4) (by decide)).2.2
    · have h9 : ds.getD 9 0 < 2 ^ 5 := ds_head hv (i := 9) (by decide)
      refine Eq.trans ?_ (five_testBit h9)
      have e : ∀ k < 5, ((asm raw ds).chainLike (128 + k)).getLsbD 120 = (ds.getD 9 0).testBit k := fun k hk => by
        have hk' : 128 + k ≤ N_CHAINS := by show _ ≤ 132; omega
        rw [asm_chainLike hk', (chainN_spec hv hk').2.2.2, bitN, if_neg (by omega), Nat.add_sub_cancel_left]
      show five (fun k => ((asm raw ds).chainLike (128 + k)).getLsbD 120) = _
      rw [five_eq, five_eq, e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide)]
    · exact (saltN_spec hv).2
    · exact (chainN_spec hv (i := 0) (by decide)).2.2.1
  · rw [show 12 + k = 11 + (1 + k) by omega, dig_chain _ (by omega), asm_chainLike (by omega), (chainN_spec hv (by omega)).2.2.1]
  · rw [dig_node _ hj, asm_node hj, (nodeN_spec hv hj).2.2]

theorem slotOf_asm {i : Nat} (h : i < 169) : (slotOf (asm raw ds) i).toNat % 2 ^ 120 = loN raw i := by
  unfold slotOf
  by_cases hi : i < 1 + N_CHAINS
  · rw [if_pos hi, asm_chainLike (by omega), (chainN_spec hv (by omega)).2.1]
  · have hi' : ¬ i < 1 + 132 := hi
    have hj : i - (1 + N_CHAINS) < N_MERKLE := by show i - (1 + 132) < 36; omega
    rw [if_neg hi, asm_node hj, (nodeN_spec hv hj).2.1, show 1 + N_CHAINS + (i - (1 + N_CHAINS)) = i by omega]

theorem encode_asm (he : FracCodec.encode smallRad ds = (raw.extractLsb' OFF_SMALL (8 * SMALL_BYTES)).toNat) : encodeSig (asm raw ds) = raw := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := offs
  have hk' : k < 22320 := lt_of_lt_of_eq hk o5
  rw [bits_encode _ hk', smallDigits_asm hv, he]
  by_cases h1 : k < OFF_CARRY
  · rw [if_pos h1, ← BitVec.testBit_toNat, testBit_low (Nat.mod_lt k (by decide)) (slotOf_asm hv (by omega)), loN,
      testBit_extract _ _ (Nat.mod_lt k (by decide)), Nat.div_add_mod]
  rw [if_neg h1]
  by_cases h2 : k < OFF_SALT
  · have hc : (k - OFF_CARRY) / 104 < 5 := by omega
    rw [if_pos h2, asm_carried hc, testBit_low (Nat.mod_lt _ (by decide)) (carryN_spec hv hc).2.1, testBit_extract _ _ (Nat.mod_lt _ (by decide))]
    exact congrArg raw.getLsbD (by omega)
  rw [if_neg h2]
  by_cases h3 : k < OFF_MID
  · have hs : k - OFF_SALT < 88 := by omega
    rw [if_pos h3, ← BitVec.testBit_toNat, testBit_low hs (show (asm raw ds).r.toNat % 2 ^ 88 = _ from (saltN_spec hv).1), testBit_extract _ _ hs]
    exact congrArg raw.getLsbD (by omega)
  rw [if_neg h3]
  by_cases h4 : k < OFF_SMALL
  · have hm : k - OFF_MID ≤ N_CHAINS := by show _ ≤ 132; omega
    rw [if_pos h4, asm_chainLike hm, (chainN_spec hv hm).2.2.2, bitN, if_pos (by omega)]
    exact congrArg raw.getLsbD (by omega)
  · rw [if_neg h4, testBit_extract _ _ (by omega)]
    exact congrArg raw.getLsbD (by omega)

end

end CodecBits

open CodecBits

theorem decode_encode {p : ParsedSig} (h : Encodable p) : decodeSig (encodeSig p) = some p := by
  rw [decodeSig_eq, enc_small h, FracCodec.decodeChecked_encode (valid_smallDigits h), Option.map_some, asm_encode]

/-- Only one byte string decodes to `p`: needed for strong unforgeability. -/
theorem encode_decode {raw : Sig} {p : ParsedSig} (h : decodeSig raw = some p) : Encodable p ∧ encodeSig p = raw := by
  rw [decodeSig_eq, Option.map_eq_some_iff] at h
  obtain ⟨ds, h1, rfl⟩ := h
  obtain ⟨he, hv⟩ := FracCodec.encode_of_decodeChecked h1
  exact ⟨encodable_asm hv, encode_asm hv he⟩

theorem decodeSig_inj {raw raw' : Sig} {p : ParsedSig} (h : decodeSig raw = some p) (h' : decodeSig raw' = some p) : raw = raw' :=
  (encode_decode h).2.symm.trans (encode_decode h').2

end ShrincsGolfCandidate.S2795
