import ShrincsGolfCandidate.Match.SkelCodec
import ShrincsGolfCandidate.S2795.CodecProof

/-!
# Only one byte string decodes to a parsed signature (`Bind2Codec.lean`)

`encode_decode`, as in `S2795/CodecProof.lean`: all 22,096 bits of an accepted string are fixed by the parsed signature, and every parsed field is in
its range (counters, nonces, remainders, top digits).
-/

namespace ShrincsGolfCandidate.S2769.Bind2

open ShrincsGolf ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.encode FracCodec.decodeChecked FracCodec.valid FracCodec.valid_iff_getD FracCodec.valid_length
  FracCodec.encode_of_decodeChecked ofBits)
open ShrincsGolfCandidate.S2795.CodecBits (getLsbD_ofBits testBit_extract testBit_low join_chain join_low getD_A getD_B getD_C ext_getD)

/-! ### Digits -/

def two (f : Nat → Bool) : Nat := ((List.range 2).map fun k => if f k then 2 ^ k else 0).sum
theorem two_eq (f : Nat → Bool) : two f = (if f 0 then 1 else 0) + (if f 1 then 2 else 0) := rfl
theorem two_testBit {x : Nat} (h : x < 2 ^ 2) : two (fun k => x.testBit k) = x := by
  have : ∀ x < 4, two (fun k => x.testBit k) = x := by decide +kernel
  exact this x h

theorem offs : OFF_STREAM = 15960 ∧ STREAM_BITS = 4138 ∧ OFF_CARRY = 20104 ∧ OFF_TOP = 20520 ∧ OFF_SALT = 20600 ∧ OFF_MID = 20688 ∧ OFF_SMALL = 20816 ∧
    8 * S_BYTES = 22088 ∧ 8 * SMALL_BYTES = 1272 := by decide

def headDig (p : ParsedSig) : List Nat :=
  [p.ctr 0, p.ctr 1, p.ctr 2, p.ctr 3, p.nonce 0, p.nonce 1, p.nonce 2, p.nonce 3, p.nonce 4, p.authTopRem / 2 ^ 80,
   p.auth0Rem 0 / 2 ^ 104, p.auth0Rem 1 / 2 ^ 104, p.auth0Rem 2 / 2 ^ 104, p.auth0Rem 3 / 2 ^ 104,
   0, p.r.toNat / 2 ^ 89, p.guard.toNat / 2 ^ 121]
def headRad : List Nat :=
  [htMaxCtr 0, htMaxCtr 1, htMaxCtr 2, htMaxCtr 3, mNonce 0, mNonce 1, mNonce 2, mNonce 3, mNonce 4, AUTH_TOP_HI,
   htAuth0HiRadix 0, htAuth0HiRadix 1, htAuth0HiRadix 2, htAuth0HiRadix 3, 1, 2 ^ 8, HI_1]

theorem mapFin {α : Type} (n : Nat) (f : Nat → α) : (List.finRange n).map (fun c => f c.val) = (List.range n).map f := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]; rfl

/-- Top digit of path node `j`. -/
def hiN (p : ParsedSig) (j : Nat) : Nat := if h : j < N_MERKLE then p.hi ⟨j, h⟩ else 0
theorem hiN_val (p : ParsedSig) (j : Fin N_MERKLE) : hiN p j.val = p.hi j := dif_pos j.isLt

theorem smallDigits_eq (p : ParsedSig) : smallDigits p = headDig p ++ (List.range N_CHAINS).map (fun i => (p.chainLike (1 + i)).toNat / 2 ^ 121)
    ++ (List.range N_MERKLE).map (hiN p) := by
  rw [← mapFin N_MERKLE (hiN p), show (fun c : Fin N_MERKLE => hiN p c.val) = p.hi from funext (hiN_val p)]; rfl
theorem smallRad_eq : smallRad = headRad ++ (List.range N_CHAINS).map (fun _ => HI_A) ++ (List.range N_MERKLE).map fun _ => HI_A := by
  rw [List.map_const', List.map_const', List.length_range, List.length_range]; rfl

theorem smallDigits_length (p : ParsedSig) : (smallDigits p).length = 185 := by
  rw [smallDigits_eq, List.length_append, List.length_append, List.length_map, List.length_map, List.length_range, List.length_range]; rfl
theorem dig_head (p : ParsedSig) {i : Nat} (h : i < 17) : (smallDigits p).getD i 0 = (headDig p).getD i 0 := by rw [smallDigits_eq, getD_A (by exact h)]
theorem dig_chain (p : ParsedSig) {i : Nat} (h : i < N_CHAINS) : (smallDigits p).getD (17 + i) 0 = (p.chainLike (1 + i)).toNat / 2 ^ 121 := by
  rw [smallDigits_eq, getD_B (a := 17) rfl h]
theorem dig_node (p : ParsedSig) {j : Nat} (h : j < N_MERKLE) : (smallDigits p).getD (17 + N_CHAINS + j) 0 = hiN p j := by
  rw [smallDigits_eq, getD_C (a := 17) rfl h]
theorem rad_head {i : Nat} (h : i < 17) : smallRad.getD i 0 = headRad.getD i 0 := by rw [smallRad_eq, getD_A (by exact h)]
theorem rad_chain {i : Nat} (h : i < N_CHAINS) : smallRad.getD (17 + i) 0 = HI_A := by rw [smallRad_eq, getD_B (a := 17) rfl h]
theorem rad_node {j : Nat} (h : j < N_MERKLE) : smallRad.getD (17 + N_CHAINS + j) 0 = HI_A := by rw [smallRad_eq, getD_C (a := 17) rfl h]

theorem idx_cases {i : Nat} (h : i < 185) : i < 17 ∨ (∃ k < N_CHAINS, i = 17 + k) ∨ ∃ j < N_MERKLE, i = 17 + N_CHAINS + j := by
  by_cases h1 : i < 17
  · exact .inl h1
  · by_cases h2 : i < 149
    · exact .inr (.inl ⟨i - 17, by show _ < 132; omega, by omega⟩)
    · exact .inr (.inr ⟨i - 149, by show _ < 36; omega, by show i = 17 + 132 + _; omega⟩)

theorem chainLike_succ (p : ParsedSig) (i : Fin N_CHAINS) : p.chainLike (1 + i.val) = p.chains i := by
  have h : 1 + i.val - 1 = i.val := by omega
  simp [ParsedSig.chainLike, h]

/-! ### The decoder in named pieces -/

def carryN (raw : Sig) (ds : List Nat) (c : Nat) : Nat := (raw.extractLsb' (OFF_CARRY + 104 * c) 104).toNat + ds.getD (10 + c) 0 * 2 ^ 104
def topN (raw : Sig) (ds : List Nat) : Nat := (raw.extractLsb' OFF_TOP 80).toNat + ds.getD 9 0 * 2 ^ 80
def bitN (raw : Sig) (_ds : List Nat) (i : Nat) : Bool :=
  if i < 128 then raw.getLsbD (OFF_MID + i) else raw.getLsbD (OFF_STREAM + STREAM_BITS + (i - 128))
def chainN (raw : Sig) (ds : List Nat) (i : Nat) : Node :=
  BitVec.ofNat 129 ((raw.extractLsb' (120 * i) 120).toNat + (if bitN raw ds i then 2 ^ 120 else 0) + ds.getD (16 + i) 0 * 2 ^ 121)
def saltN (raw : Sig) (ds : List Nat) : RVal :=
  BitVec.ofNat R_BITS ((raw.extractLsb' OFF_SALT 88).toNat + (if raw.getLsbD (OFF_STREAM + STREAM_BITS + 5) then 2 ^ 88 else 0) + ds.getD 15 0 * 2 ^ 89)

def asm (raw : Sig) (ds : List Nat) : ParsedSig where
  r := saltN raw ds
  ctr l := ds.getD l.val 0
  nonce t := ds.getD (4 + t.val) 0
  authTopRem := topN raw ds
  auth0Rem l := carryN raw ds l.val
  guard := chainN raw ds 0
  chains i := chainN raw ds (1 + i.val)
  hi j := ds.getD (17 + N_CHAINS + j.val) 0
  stream := raw.extractLsb' OFF_STREAM STREAM_BITS

theorem decodeSig_eq (raw : Sig) :
    decodeSig raw = (FracCodec.decodeChecked smallRad (raw.extractLsb' OFF_SMALL (8 * SMALL_BYTES)).toNat).map (asm raw) := by
  unfold decodeSig
  cases FracCodec.decodeChecked smallRad (raw.extractLsb' OFF_SMALL (8 * SMALL_BYTES)).toNat <;> rfl

theorem bits_encode (p : ParsedSig) {k : Nat} (h : k < 22088) : (encodeSig p).getLsbD k =
    if k < OFF_STREAM then (p.chainLike (k / 120)).getLsbD (k % 120)
    else if k < OFF_STREAM + STREAM_BITS then p.stream.getLsbD (k - OFF_STREAM)
    else if k < OFF_STREAM + STREAM_BITS + 5 then (p.chainLike (128 + (k - (OFF_STREAM + STREAM_BITS)))).getLsbD 120
    else if k < OFF_CARRY then p.r.getLsbD 88
    else if k < OFF_TOP then (p.carried ((k - OFF_CARRY) / 104)).testBit ((k - OFF_CARRY) % 104)
    else if k < OFF_SALT then p.authTopRem.testBit (k - OFF_TOP)
    else if k < OFF_MID then p.r.getLsbD (k - OFF_SALT)
    else if k < OFF_SMALL then (p.chainLike (k - OFF_MID)).getLsbD 120
    else (FracCodec.encode smallRad (smallDigits p)).testBit (k - OFF_SMALL) := by
  rw [encodeSig, getLsbD_ofBits, decide_eq_true (by rw [offs.2.2.2.2.2.2.2.1]; exact h), Bool.true_and]

/-! ### Encoding a decoded signature -/

section
variable {raw : Sig} {ds : List Nat} (hv : FracCodec.valid smallRad ds = true)
include hv

theorem ds_lt {i : Nat} (h : i < 185) : ds.getD i 0 < smallRad.getD i 0 := by
  obtain ⟨hl, hi⟩ := (FracCodec.valid_iff_getD _ _).1 hv
  exact hi i (by rw [hl, smallRad_length]; exact h)
theorem ds_head {i : Nat} (h : i < 17) : ds.getD i 0 < headRad.getD i 0 := by
  have := ds_lt hv (i := i) (by omega); rwa [rad_head h] at this
theorem ds_chain {i : Nat} (h : i ≤ N_CHAINS) : ds.getD (16 + i) 0 < if i = 0 then HI_1 else HI_A := by
  have h' : i ≤ 132 := h
  rcases i with _ | i
  · exact ds_head hv (i := 16) (by decide)
  · have := ds_lt hv (i := 17 + i) (by omega)
    rwa [rad_chain (by omega), show 17 + i = 16 + (i + 1) by omega] at this
theorem ds_node {j : Nat} (h : j < N_MERKLE) : ds.getD (17 + N_CHAINS + j) 0 < HI_A := by
  have h' : j < 36 := h
  have := ds_lt hv (i := 17 + N_CHAINS + j) (by show 17 + 132 + j < 185; omega)
  rwa [rad_node h] at this

theorem chainN_spec {i : Nat} (h : i ≤ N_CHAINS) : (chainN raw ds i).toNat % 2 ^ 120 = (raw.extractLsb' (120 * i) 120).toNat ∧
    (chainN raw ds i).toNat / 2 ^ 121 = ds.getD (16 + i) 0 ∧ (chainN raw ds i).getLsbD 120 = bitN raw ds i :=
  (join_chain _ (raw.extractLsb' (120 * i) 120).isLt (lt_trans (ds_chain hv h) (by split_ifs <;> decide))).2

theorem carryN_spec {c : Nat} (h : c < 4) : carryN raw ds c < htAuth0HiRadix c * 2 ^ 104 ∧
    carryN raw ds c % 2 ^ 104 = (raw.extractLsb' (OFF_CARRY + 104 * c) 104).toNat ∧ carryN raw ds c / 2 ^ 104 = ds.getD (10 + c) 0 := by
  have hd : ds.getD (10 + c) 0 < htAuth0HiRadix c := by
    have := ds_head hv (i := 10 + c) (by omega)
    interval_cases c <;> exact this
  obtain ⟨h1, -, h3, h4⟩ := join_low (n := 112) (raw.extractLsb' (OFF_CARRY + 104 * c) 104).isLt hd (by interval_cases c <;> decide +kernel)
  exact ⟨h1, h3, h4⟩

theorem topN_spec : topN raw ds < AUTH_TOP_HI * 2 ^ 80 ∧ topN raw ds % 2 ^ 80 = (raw.extractLsb' OFF_TOP 80).toNat ∧ topN raw ds / 2 ^ 80 = ds.getD 9 0 := by
  obtain ⟨h1, -, h3, h4⟩ := join_low (n := 100) (raw.extractLsb' OFF_TOP 80).isLt (ds_head hv (i := 9) (by decide)) (by decide +kernel)
  exact ⟨h1, h3, h4⟩

theorem saltN_spec : (saltN raw ds).toNat % 2 ^ 88 = (raw.extractLsb' OFF_SALT 88).toNat ∧
    (saltN raw ds).toNat / 2 ^ 89 = ds.getD 15 0 ∧ (saltN raw ds).getLsbD 88 = raw.getLsbD (OFF_STREAM + STREAM_BITS + 5) := by
  have hlo : (raw.extractLsb' OFF_SALT 88).toNat < 2 ^ 88 := (raw.extractLsb' OFF_SALT 88).isLt
  have hhi : ds.getD 15 0 < 2 ^ 8 := ds_head hv (i := 15) (by decide)
  set lo := (raw.extractLsb' OFF_SALT 88).toNat
  set b := raw.getLsbD (OFF_STREAM + STREAM_BITS + 5)
  have hlt : lo + (if b then 2 ^ 88 else 0) + ds.getD 15 0 * 2 ^ 89 < 2 ^ 97 := by
    have : (if b then 2 ^ 88 else 0) ≤ 2 ^ 88 := by cases b <;> simp
    have h2 : 2 ^ 89 = 2 * 2 ^ 88 := by decide
    have h3 : 2 ^ 97 = 2 ^ 8 * 2 ^ 89 := by decide
    omega
  have hn : (saltN raw ds).toNat = lo + (if b then 2 ^ 88 else 0) + ds.getD 15 0 * 2 ^ 89 := by
    unfold saltN; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  refine ⟨?_, ?_, ?_⟩
  · rw [hn]
    have e1 : lo + (if b then 2 ^ 88 else 0) + ds.getD 15 0 * 2 ^ 89 = lo + ((if b then 1 else 0) + ds.getD 15 0 * 2) * 2 ^ 88 := by
      cases b <;> simp <;> ring
    rw [e1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]
  · rw [hn]
    have hlow : lo + (if b then 2 ^ 88 else 0) < 2 ^ 89 := by
      have : (if b then 2 ^ 88 else 0) ≤ 2 ^ 88 := by cases b <;> simp
      have h2 : 2 ^ 89 = 2 * 2 ^ 88 := by decide
      omega
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlow, Nat.zero_add]
  · rw [← BitVec.testBit_toNat, hn, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have e1 : lo + (if b then 2 ^ 88 else 0) + ds.getD 15 0 * 2 ^ 89 = lo + ((if b then 1 else 0) + 2 * ds.getD 15 0) * 2 ^ 88 := by
      cases b <;> simp <;> ring
    rw [e1, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo, Nat.zero_add]
    cases b <;> simp

omit hv in
theorem asm_chainLike {i : Nat} (h : i ≤ N_CHAINS) : (asm raw ds).chainLike i = chainN raw ds i := by
  rcases i with _ | i
  · rfl
  · rw [Nat.add_comm i 1]; exact chainLike_succ (asm raw ds) ⟨i, h⟩
omit hv in
theorem asm_carried {c : Nat} (h : c < 4) : (asm raw ds).carried c = carryN raw ds c := dif_pos h

theorem encodable_asm : Encodable (asm raw ds) := by
  refine ⟨fun l => ?_, fun t => ?_, (topN_spec hv).1, fun l => (carryN_spec hv l.isLt).1, ?_, fun i => ?_, fun j => ds_node hv j.isLt⟩
  · have := ds_head hv (i := l.val) (by omega)
    fin_cases l <;> exact this
  · have := ds_head hv (i := 4 + t.val) (by omega)
    fin_cases t <;> exact this
  · have h := ds_chain hv (i := 0) (by decide)
    have := (chainN_spec hv (raw := raw) (i := 0) (by decide)).2.1
    rw [← this] at h
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).1 h
  · have h := ds_chain hv (i := 1 + i.val) (by omega)
    have := (chainN_spec hv (raw := raw) (i := 1 + i.val) (by omega)).2.1
    rw [← this, if_neg (by omega)] at h
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).1 h

theorem smallDigits_asm : smallDigits (asm raw ds) = ds := by
  refine ext_getD (smallDigits_length _) ((FracCodec.valid_length hv).trans smallRad_length) fun i hi => ?_
  rcases idx_cases hi with hi | ⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩
  · rw [dig_head _ hi]
    interval_cases i <;> simp only [headDig, List.getD_cons_succ, List.getD_cons_zero]
    iterate 9 rfl
    · exact (topN_spec hv).2.2
    · exact (carryN_spec hv (c := 0) (by decide)).2.2
    · exact (carryN_spec hv (c := 1) (by decide)).2.2
    · exact (carryN_spec hv (c := 2) (by decide)).2.2
    · exact (carryN_spec hv (c := 3) (by decide)).2.2
    · have h9 : ds.getD 14 0 < 1 := ds_head hv (i := 14) (by decide)
      omega
    · exact (saltN_spec hv).2.1
    · exact (chainN_spec hv (i := 0) (by decide)).2.1
  · rw [dig_chain _ hk, asm_chainLike (by omega), (chainN_spec hv (by omega)).2.1, show 16 + (1 + k) = 17 + k by omega]
  · rw [dig_node _ hj]; exact hiN_val (asm raw ds) ⟨j, hj⟩

theorem encode_asm (he : FracCodec.encode smallRad ds = (raw.extractLsb' OFF_SMALL (8 * SMALL_BYTES)).toNat) : encodeSig (asm raw ds) = raw := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ := offs
  have hk' : k < 22088 := lt_of_lt_of_eq hk o8
  have hN : N_CHAINS = 132 := rfl
  rw [bits_encode _ hk', smallDigits_asm hv, he]
  by_cases h1 : k < OFF_STREAM
  · have hc : k / 120 ≤ N_CHAINS := by omega
    rw [if_pos h1, asm_chainLike hc, ← BitVec.testBit_toNat, testBit_low (Nat.mod_lt k (by decide)) (chainN_spec hv hc).1,
      testBit_extract _ _ (Nat.mod_lt k (by decide)), Nat.div_add_mod]
  rw [if_neg h1]
  by_cases h2 : k < OFF_STREAM + STREAM_BITS
  · rw [if_pos h2, ← BitVec.testBit_toNat]
    refine (testBit_extract raw OFF_STREAM (by omega)).trans (congrArg raw.getLsbD (by omega))
  rw [if_neg h2]
  by_cases h3a : k < OFF_STREAM + STREAM_BITS + 5
  · rw [if_pos h3a, asm_chainLike (by omega), (chainN_spec hv (by omega)).2.2, bitN, if_neg (by omega)]
    exact congrArg raw.getLsbD (by omega)
  rw [if_neg h3a]
  by_cases h3b : k < OFF_CARRY
  · rw [if_pos h3b]
    exact (saltN_spec hv).2.2.trans (congrArg raw.getLsbD (by omega))
  rw [if_neg h3b]
  by_cases h4 : k < OFF_TOP
  · have hc : (k - OFF_CARRY) / 104 < 4 := by omega
    rw [if_pos h4, asm_carried hc, testBit_low (Nat.mod_lt _ (by decide)) (carryN_spec hv hc).2.1, testBit_extract _ _ (Nat.mod_lt _ (by decide))]
    exact congrArg raw.getLsbD (by omega)
  rw [if_neg h4]
  by_cases h5 : k < OFF_SALT
  · have hs : k - OFF_TOP < 80 := by omega
    rw [if_pos h5, testBit_low hs (show (asm raw ds).authTopRem % 2 ^ 80 = _ from (topN_spec hv).2.1), testBit_extract _ _ hs]
    exact congrArg raw.getLsbD (by omega)
  rw [if_neg h5]
  by_cases h6 : k < OFF_MID
  · have hs : k - OFF_SALT < 88 := by omega
    rw [if_pos h6, ← BitVec.testBit_toNat, testBit_low hs (show (asm raw ds).r.toNat % 2 ^ 88 = _ from (saltN_spec hv).1), testBit_extract _ _ hs]
    exact congrArg raw.getLsbD (by omega)
  rw [if_neg h6]
  by_cases h7 : k < OFF_SMALL
  · have hm : k - OFF_MID ≤ N_CHAINS := by omega
    rw [if_pos h7, asm_chainLike hm, (chainN_spec hv hm).2.2, bitN, if_pos (by omega)]
    exact congrArg raw.getLsbD (by omega)
  · rw [if_neg h7, testBit_extract _ _ (by omega)]
    exact congrArg raw.getLsbD (by omega)

end

/-- **Only one byte string decodes to `p`**, and every field of `p` is in its range. -/
theorem encode_decode {raw : Sig} {p : ParsedSig} (h : decodeSig raw = some p) : Encodable p ∧ encodeSig p = raw := by
  rw [decodeSig_eq, Option.map_eq_some_iff] at h
  obtain ⟨ds, h1, rfl⟩ := h
  obtain ⟨he, hv⟩ := FracCodec.encode_of_decodeChecked h1
  exact ⟨encodable_asm hv, encode_asm hv he⟩

end ShrincsGolfCandidate.S2769.Bind2
