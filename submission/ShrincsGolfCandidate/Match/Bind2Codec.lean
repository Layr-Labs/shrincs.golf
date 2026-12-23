-- Modified 2026-12-18 by Kasimir. Use the paired 2,753-byte wire and matching carry.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.SkelCodec
import ShrincsGolfCandidate.S2795.CodecProof
set_option debug.skipKernelTC true

/-!
# Only one byte string decodes to a parsed signature (`Bind2Codec.lean`)

`encode_decode`, as in `S2795/CodecProof.lean`: all 22,032 bits of an accepted string are fixed by the parsed signature, and every parsed field is in
its range (counters, nonces, remainders, top digits).
-/

namespace ShrincsGolfCandidate.S2769.Bind2

open ShrincsGolf ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.encode FracCodec.decodeChecked FracCodec.valid FracCodec.valid_iff_getD FracCodec.valid_length
  FracCodec.encode_of_decodeChecked ofBits)
open ShrincsGolfCandidate.S2795.CodecBits (getLsbD_ofBits testBit_extract testBit_low join_low getD_A getD_B getD_C ext_getD)

/-! ### Digits -/

theorem offs : OFF_CHAIN = 91 ∧ OFF_TOP = 16184 ∧ OFF_CARRY = 16264 ∧
    OFF_STREAM = 16684 ∧ OFF_SMALL = 20820 ∧ STREAM_BITS = 4136 ∧
    SMALL_BITS = 1204 ∧ 8 * S_BYTES = 22024 := by decide

def headDig (p : ParsedSig) : List Nat :=
  [p.nonce 0, p.nonce 1, p.nonce 2, p.nonce 3, p.nonce 4, p.authTopRem / 2 ^ 80,
   p.auth0Rem 0 / 2 ^ 105, p.auth0Rem 1 / 2 ^ 105, p.auth0Rem 2 / 2 ^ 105,
   p.auth0Rem 3 / 2 ^ 105, p.guard.toNat / 2 ^ 121]
def headRad : List Nat :=
  [mNonce 0, mNonce 1, mNonce 2, mNonce 3, mNonce 4, AUTH_TOP_HI,
   htAuth0HiRadix 0, htAuth0HiRadix 1, htAuth0HiRadix 2, htAuth0HiRadix 3, HI_1]

theorem mapFin {α : Type} (n : Nat) (f : Nat → α) : (List.finRange n).map (fun c => f c.val) = (List.range n).map f := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]; rfl

/-- Top digit of path node `j`. -/
def hiN (p : ParsedSig) (j : Nat) : Nat := if h : j < N_MERKLE then p.hi ⟨j, h⟩ else 0
theorem hiN_val (p : ParsedSig) (j : Fin N_MERKLE) : hiN p j.val = p.hi j := dif_pos j.isLt

theorem smallDigits_eq (p : ParsedSig) : smallDigits p = headDig p ++ (List.range N_CHAINS).map (fun i => (p.chainLike (1 + i)).toNat / 2 ^ 121)
    ++ (List.range N_MERKLE).map (hiN p) := by
  rw [← mapFin N_MERKLE (hiN p), show (fun c : Fin N_MERKLE => hiN p c.val) = p.hi from funext (hiN_val p)]; rfl
theorem smallRad_eq : smallRad = headRad ++ (List.range N_CHAINS).map (fun _ => HI_A) ++ (List.range N_MERKLE).map fun j => pathRad.getD j 0 := by
  rw [List.map_const', List.length_range]; rfl

theorem smallDigits_length (p : ParsedSig) : (smallDigits p).length = 179 := by
  rw [smallDigits_eq, List.length_append, List.length_append, List.length_map, List.length_map, List.length_range, List.length_range]; rfl
theorem dig_head (p : ParsedSig) {i : Nat} (h : i < 11) : (smallDigits p).getD i 0 = (headDig p).getD i 0 := by rw [smallDigits_eq, getD_A (by exact h)]
theorem dig_chain (p : ParsedSig) {i : Nat} (h : i < N_CHAINS) : (smallDigits p).getD (11 + i) 0 = (p.chainLike (1 + i)).toNat / 2 ^ 121 := by
  rw [smallDigits_eq, getD_B (a := 11) rfl h]
theorem dig_node (p : ParsedSig) {j : Nat} (h : j < N_MERKLE) : (smallDigits p).getD (11 + N_CHAINS + j) 0 = hiN p j := by
  rw [smallDigits_eq, getD_C (a := 11) rfl h]
theorem rad_head {i : Nat} (h : i < 11) : smallRad.getD i 0 = headRad.getD i 0 := by rw [smallRad_eq, getD_A (by exact h)]
theorem rad_chain {i : Nat} (h : i < N_CHAINS) : smallRad.getD (11 + i) 0 = HI_A := by rw [smallRad_eq, getD_B (a := 11) rfl h]
theorem rad_node {j : Nat} (h : j < N_MERKLE) : smallRad.getD (11 + N_CHAINS + j) 0 = pathRad.getD j 0 := by rw [smallRad_eq, getD_C (a := 11) rfl h]

theorem idx_cases {i : Nat} (h : i < 179) : i < 11 ∨ (∃ k < N_CHAINS, i = 11 + k) ∨ ∃ j < N_MERKLE, i = 11 + N_CHAINS + j := by
  by_cases h1 : i < 11
  · exact .inl h1
  · by_cases h2 : i < 143
    · exact .inr (.inl ⟨i - 11, by show _ < 132; omega, by omega⟩)
    · exact .inr (.inr ⟨i - 143, by show _ < 36; omega, by show i = 11 + 132 + _; omega⟩)

theorem chainLike_succ (p : ParsedSig) (i : Fin N_CHAINS) : p.chainLike (1 + i.val) = p.chains i := by
  have h : 1 + i.val - 1 = i.val := by omega
  simp [ParsedSig.chainLike, h]

/-! ### The decoder in named pieces -/

def carryN (raw : Sig) (ds : List Nat) (c : Nat) : Nat := (raw.extractLsb' (OFF_CARRY + 105 * c) 105).toNat + ds.getD (6 + c) 0 * 2 ^ 105
def topN (raw : Sig) (ds : List Nat) : Nat := (raw.extractLsb' OFF_TOP 80).toNat + ds.getD 5 0 * 2 ^ 80
def chainN (raw : Sig) (ds : List Nat) (i : Nat) : Node :=
  BitVec.ofNat 129 ((raw.extractLsb' (OFF_CHAIN + 121 * i) 121).toNat + ds.getD (10 + i) 0 * 2 ^ 121)
def saltN (raw : Sig) : MRVal := raw.extractLsb' OFF_SALT SALT_BITS

def asm (raw : Sig) (ds : List Nat) : ParsedSig where
  r := saltN raw
  ctr _ := 0
  nonce t := ds.getD t.val 0
  authTopRem := topN raw ds
  auth0Rem l := carryN raw ds l.val
  guard := chainN raw ds 0
  chains i := chainN raw ds (1 + i.val)
  hi j := ds.getD (11 + N_CHAINS + j.val) 0
  stream := raw.extractLsb' OFF_STREAM STREAM_BITS

theorem decodeSig_eq (raw : Sig) :
    decodeSig raw = if (saltN raw).toNat < SALT_P then
      (FracCodec.decodeChecked smallRad (raw.extractLsb' OFF_SMALL SMALL_BITS).toNat).map (asm raw)
    else none := by
  simp only [decodeSig, saltN]
  cases FracCodec.decodeChecked smallRad (raw.extractLsb' OFF_SMALL SMALL_BITS).toNat <;> rfl

theorem bits_encode (p : ParsedSig) {k : Nat} (h : k < 22024) : (encodeSig p).getLsbD k =
    if k < OFF_CHAIN then p.r.getLsbD k
    else if k < OFF_TOP then (p.chainLike ((k - OFF_CHAIN) / 121)).getLsbD ((k - OFF_CHAIN) % 121)
    else if k < OFF_CARRY then p.authTopRem.testBit (k - OFF_TOP)
    else if k < OFF_STREAM then (p.carried ((k - OFF_CARRY) / 105)).testBit ((k - OFF_CARRY) % 105)
    else if k < OFF_SMALL then p.stream.getLsbD (k - OFF_STREAM)
    else (FracCodec.encode smallRad (smallDigits p)).testBit (k - OFF_SMALL) := by
  rw [encodeSig, getLsbD_ofBits, decide_eq_true (show k < 8 * S_BYTES from h), Bool.true_and]

/-! ### Encoding a decoded signature -/

section
variable {raw : Sig} {ds : List Nat} (hv : FracCodec.valid smallRad ds = true)
include hv

theorem ds_lt {i : Nat} (h : i < 179) : ds.getD i 0 < smallRad.getD i 0 := by
  obtain ⟨hl, hi⟩ := (FracCodec.valid_iff_getD _ _).1 hv
  exact hi i (by rw [hl, smallRad_length]; exact h)
theorem ds_head {i : Nat} (h : i < 11) : ds.getD i 0 < headRad.getD i 0 := by
  have := ds_lt hv (i := i) (by omega); rwa [rad_head h] at this
theorem ds_chain {i : Nat} (h : i ≤ N_CHAINS) : ds.getD (10 + i) 0 < if i = 0 then HI_1 else HI_A := by
  have h' : i ≤ 132 := h
  rcases i with _ | i
  · exact ds_head hv (i := 10) (by decide)
  · have := ds_lt hv (i := 11 + i) (by omega)
    rwa [rad_chain (by omega), show 11 + i = 10 + (i + 1) by omega] at this
theorem ds_node {j : Nat} (h : j < N_MERKLE) : ds.getD (11 + N_CHAINS + j) 0 < pathRad.getD j 0 := by
  have h' : j < 36 := h
  have := ds_lt hv (i := 11 + N_CHAINS + j) (by show 11 + 132 + j < 179; omega)
  rwa [rad_node h] at this

theorem chainN_spec {i : Nat} (h : i ≤ N_CHAINS) :
    (chainN raw ds i).toNat % 2 ^ 121 = (raw.extractLsb' (OFF_CHAIN + 121 * i) 121).toNat ∧
    (chainN raw ds i).toNat / 2 ^ 121 = ds.getD (10 + i) 0 := by
  obtain ⟨-,he,hlo,hhi⟩ := join_low (n := 129)
    (raw.extractLsb' (OFF_CHAIN + 121 * i) 121).isLt (ds_chain hv h) (by split <;> decide)
  rw [chainN, he]; exact ⟨hlo,hhi⟩

theorem carryN_spec {c : Nat} (h : c < 4) : carryN raw ds c < htAuth0HiRadix c * 2 ^ 105 ∧
    carryN raw ds c % 2 ^ 105 = (raw.extractLsb' (OFF_CARRY + 105 * c) 105).toNat ∧ carryN raw ds c / 2 ^ 105 = ds.getD (6 + c) 0 := by
  have hd : ds.getD (6 + c) 0 < htAuth0HiRadix c := by
    have := ds_head hv (i := 6 + c) (by omega)
    interval_cases c <;> exact this
  obtain ⟨h1, -, h3, h4⟩ := join_low (n := 112) (raw.extractLsb' (OFF_CARRY + 105 * c) 105).isLt hd (by interval_cases c <;> decide +kernel)
  exact ⟨h1, h3, h4⟩

theorem topN_spec : topN raw ds < AUTH_TOP_HI * 2 ^ 80 ∧ topN raw ds % 2 ^ 80 = (raw.extractLsb' OFF_TOP 80).toNat ∧ topN raw ds / 2 ^ 80 = ds.getD 5 0 := by
  obtain ⟨h1, -, h3, h4⟩ := join_low (n := 100) (raw.extractLsb' OFF_TOP 80).isLt (ds_head hv (i := 5) (by decide)) (by decide +kernel)
  exact ⟨h1, h3, h4⟩

omit hv in
theorem asm_chainLike {i : Nat} (h : i ≤ N_CHAINS) : (asm raw ds).chainLike i = chainN raw ds i := by
  rcases i with _ | i
  · rfl
  · rw [Nat.add_comm i 1]; exact chainLike_succ (asm raw ds) ⟨i, h⟩
omit hv in
theorem asm_carried {c : Nat} (h : c < 4) : (asm raw ds).carried c = carryN raw ds c := dif_pos h

theorem encodable_asm (hs : (saltN raw).toNat < SALT_P) : Encodable (asm raw ds) := by
  refine ⟨fun l => ?_, fun t => ?_, (topN_spec hv).1, fun l => (carryN_spec hv l.isLt).1, ?_, fun i => ?_, fun j => ds_node hv j.isLt, hs⟩
  · fin_cases l <;> exact Nat.one_pos
  · have := ds_head hv (i := t.val) (by omega)
    fin_cases t <;> exact this
  · have h := ds_chain hv (i := 0) (by decide)
    have := (chainN_spec hv (raw := raw) (i := 0) (by decide)).2
    rw [← this] at h
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).1 h
  · have h := ds_chain hv (i := 1 + i.val) (by omega)
    have := (chainN_spec hv (raw := raw) (i := 1 + i.val) (by omega)).2
    rw [← this, if_neg (by omega)] at h
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).1 h

theorem smallDigits_asm : smallDigits (asm raw ds) = ds := by
  refine ext_getD (smallDigits_length _) ((FracCodec.valid_length hv).trans smallRad_length) fun i hi => ?_
  rcases idx_cases hi with hi | ⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩
  · rw [dig_head _ hi]
    interval_cases i <;> simp only [headDig, List.getD_cons_succ, List.getD_cons_zero]
    iterate 5 rfl
    · exact (topN_spec hv).2.2
    · exact (carryN_spec hv (c := 0) (by decide)).2.2
    · exact (carryN_spec hv (c := 1) (by decide)).2.2
    · exact (carryN_spec hv (c := 2) (by decide)).2.2
    · exact (carryN_spec hv (c := 3) (by decide)).2.2
    · exact (chainN_spec hv (i := 0) (by decide)).2
  · rw [dig_chain _ hk, asm_chainLike (by omega), (chainN_spec hv (by omega)).2, show 10 + (1 + k) = 11 + k by omega]
  · rw [dig_node _ hj]; exact hiN_val (asm raw ds) ⟨j, hj⟩

theorem encode_asm (he : FracCodec.encode smallRad ds = (raw.extractLsb' OFF_SMALL SMALL_BITS).toNat) :
    encodeSig (asm raw ds) = raw := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  obtain ⟨o1,o2,o3,o4,o5,o6,o7,o8⟩ := offs
  have hk' : k < 22024 := hk
  have hN : N_CHAINS = 132 := rfl
  rw [bits_encode _ hk', smallDigits_asm hv, he]
  split
  · rw [← BitVec.testBit_toNat]
    exact (testBit_extract raw 0 (w := 91) (by omega : k < 91)).trans (by rw [Nat.zero_add])
  split
  · have hc : (k - OFF_CHAIN) / 121 ≤ N_CHAINS := by omega
    rw [asm_chainLike hc, ← BitVec.testBit_toNat, testBit_low (Nat.mod_lt _ (by decide)) (chainN_spec hv hc).1,
      testBit_extract _ _ (Nat.mod_lt _ (by decide))]
    exact congrArg raw.getLsbD (by omega)
  split
  · have hs : k - OFF_TOP < 80 := by omega
    rw [testBit_low hs (show (asm raw ds).authTopRem % 2 ^ 80 = _ from (topN_spec hv).2.1), testBit_extract _ _ hs]
    exact congrArg raw.getLsbD (by omega)
  split
  · have hc : (k - OFF_CARRY) / 105 < 4 := by omega
    rw [asm_carried hc, testBit_low (Nat.mod_lt _ (by decide)) (carryN_spec hv hc).2.1,
      testBit_extract _ _ (Nat.mod_lt _ (by decide))]
    exact congrArg raw.getLsbD (by omega)
  split
  · rw [← BitVec.testBit_toNat]
    exact (testBit_extract raw OFF_STREAM (by omega : k - OFF_STREAM < STREAM_BITS)).trans
      (congrArg raw.getLsbD (by omega))
  · rw [testBit_extract _ _ (by omega)]
    exact congrArg raw.getLsbD (by omega)

end

/-- Canonical salts and mixed-radix checking exclude alternate encodings. -/
theorem encode_decode {raw : Sig} {p : ParsedSig} (h : decodeSig raw = some p) :
    Encodable p ∧ encodeSig p = raw := by
  rw [decodeSig_eq] at h
  split at h
  · rename_i hs
    obtain ⟨ds, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨he,hv⟩ := FracCodec.encode_of_decodeChecked h1
    exact ⟨encodable_asm hv hs, encode_asm hv he⟩
  · cases h

end ShrincsGolfCandidate.S2769.Bind2
