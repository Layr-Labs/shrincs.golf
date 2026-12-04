import ShrincsGolfCandidate.Wct5.Wire
import ShrincsGolfCandidate.Wct5.Codebook

/-!
# WCT5-H43 (`M2-3424`) Functional Specification (`keygen`, `sign`, `verify`) and Canonical Signature Codec

Defines the ideal `OracleComp HashSpec` programs for `M2-3424` (`S = 3424` B), proves:
- canonical encoding/decoding bijection (`decodeSig_encodeSig`, `encodeSig_of_decodeSig`, `decodeSig_inj`),
- non-malleable unused chain hi-bit check (`checkHiZero`) right after `wctUnrank` / `decodeWots`,
- functional correctness (`honest_correct : signIdeal → verifyIdeal`),
- exact deterministic compression counts for `keygen` (`367,871`), `signWctLoop` (`317,947`),
  and `verify` (`≤ 2,807`).
-/

namespace ShrincsGolfCandidate.Wct5.Scheme

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Wire
open ShrincsGolfCandidate.Wct5.Codebook

/-! ### Canonical Signature Encoding / Decoding (`S = 3424` B, zero wasted bits) -/

structure ParsedSig where
  r      : BitVec 128
  nodeLo : Fin TOTAL_NODES → BitVec 128
  hiBits : BitVec HI_BITS
  ctrsHt : Fin D_LAYERS → BitVec 23
  ctrFts : BitVec 25
  deriving DecidableEq

/-- Pack `ParsedSig` into exactly `3424` bytes (`27392` bits) in little-endian layout:
    - `0..15` (`bits 0..127`): `R`
    - `16..3391` (`bits 128..27135`): `211 × 128`-bit node low halves
    - `bits 27136..27251`: `116` bipartite high bits (`OFF_HI = 3392`)
    - `bits 27252..27366`: `5 × 23`-bit `ctrsHt` (LE)
    - `bits 27367..27391`: `25`-bit `ctrFts` (LE, top 25 bits of aligned qword at byte `3416`) -/
def sigBit (p : ParsedSig) (i : Nat) : Bool :=
  if i < 128 then p.r.getLsbD i
  else if i < 8 * OFF_HI then
    let k := (i - 128) / 128
    let b := (i - 128) % 128
    if hk : k < TOTAL_NODES then (p.nodeLo ⟨k, hk⟩).getLsbD b else false
  else if i < OFF_CTR_HT_BIT then
    p.hiBits.getLsbD (i - 8 * OFF_HI)
  else if i < OFF_CTR_FTS_BIT then
    let l := (i - OFF_CTR_HT_BIT) / 23
    let b := (i - OFF_CTR_HT_BIT) % 23
    if hl : l < D_LAYERS then (p.ctrsHt ⟨l, hl⟩).getLsbD b else false
  else
    p.ctrFts.getLsbD (i - OFF_CTR_FTS_BIT)

def encodeSig (p : ParsedSig) : Bytes S_BYTES :=
  bitVecOfFn (8 * S_BYTES) (sigBit p)

def decodeSig (sig : Bytes S_BYTES) : Option ParsedSig :=
  some {
    r      := sig.extractLsb' 0 128
    nodeLo := fun k => sig.extractLsb' (8 * (OFF_NODES + 16 * k.val)) 128
    hiBits := sig.extractLsb' (8 * OFF_HI) HI_BITS
    ctrsHt := fun l => sig.extractLsb' (OFF_CTR_HT_BIT + 23 * l.val) 23
    ctrFts := sig.extractLsb' OFF_CTR_FTS_BIT 25
  }

private theorem getLsbD_encodeSig (p : ParsedSig) (i : Nat) (hi : i < 8 * S_BYTES) :
    (encodeSig p).getLsbD i = sigBit p i :=
  getLsbD_bitVecOfFn (8 * S_BYTES) (sigBit p) i hi

theorem decodeSig_encodeSig (p : ParsedSig) : decodeSig (encodeSig p) = some p := by
  unfold decodeSig
  simp only [Option.some.injEq]
  have hr : (encodeSig p).extractLsb' 0 128 = p.r := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, hi, decide_true, Bool.true_and]
    rw [getLsbD_encodeSig _ _ (by simp [S_BYTES]; omega)]
    unfold sigBit; rw [if_pos hi]
  have hnodes : (fun k : Fin TOTAL_NODES =>
      (encodeSig p).extractLsb' (8 * (OFF_NODES + 16 * k.val)) 128) = p.nodeLo := by
    funext k
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    have hlt : 8 * (OFF_NODES + 16 * k.val) + i < 8 * S_BYTES := by
      have := k.isLt; simp [OFF_NODES, TOTAL_NODES, S_BYTES] at *; omega
    rw [getLsbD_encodeSig _ _ hlt]
    unfold sigBit
    have h1 : ¬ (8 * (OFF_NODES + 16 * k.val) + i < 128) := by simp [OFF_NODES]; omega
    have h2 : 8 * (OFF_NODES + 16 * k.val) + i < 8 * OFF_HI := by
      have := k.isLt; simp [OFF_NODES, OFF_HI, TOTAL_NODES] at *; omega
    have hdiv : (8 * (OFF_NODES + 16 * k.val) + i - 128) / 128 = k.val := by
      simp [OFF_NODES]; omega
    have hmod : (8 * (OFF_NODES + 16 * k.val) + i - 128) % 128 = i := by
      simp [OFF_NODES]; omega
    rw [if_neg h1, if_pos h2]; dsimp only
    rw [hdiv, hmod, dif_pos k.isLt]
  have hhi : (encodeSig p).extractLsb' (8 * OFF_HI) HI_BITS = p.hiBits := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    have hlt : 8 * OFF_HI + i < 8 * S_BYTES := by
      simp [OFF_HI, HI_BITS, S_BYTES] at *; omega
    rw [getLsbD_encodeSig _ _ hlt]
    unfold sigBit
    have h1 : ¬ (8 * OFF_HI + i < 128) := by simp [OFF_HI]; omega
    have h2 : ¬ (8 * OFF_HI + i < 8 * OFF_HI) := by omega
    have h3 : 8 * OFF_HI + i < OFF_CTR_HT_BIT := by simp [OFF_CTR_HT_BIT]; omega
    rw [if_neg h1, if_neg h2, if_pos h3]
    exact congrArg p.hiBits.getLsbD (by omega)
  have hht : (fun l : Fin D_LAYERS => (encodeSig p).extractLsb' (OFF_CTR_HT_BIT + 23 * l.val) 23) = p.ctrsHt := by
    funext l
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    have hlt : OFF_CTR_HT_BIT + 23 * l.val + i < 8 * S_BYTES := by
      have := l.isLt; simp [OFF_CTR_HT_BIT, OFF_HI, HI_BITS, D_LAYERS, S_BYTES] at *; omega
    rw [getLsbD_encodeSig _ _ hlt]
    unfold sigBit
    have h1 : ¬ (OFF_CTR_HT_BIT + 23 * l.val + i < 128) := by simp [OFF_CTR_HT_BIT, OFF_HI, HI_BITS]; omega
    have h2 : ¬ (OFF_CTR_HT_BIT + 23 * l.val + i < 8 * OFF_HI) := by simp [OFF_CTR_HT_BIT, HI_BITS]; omega
    have h3 : ¬ (OFF_CTR_HT_BIT + 23 * l.val + i < OFF_CTR_HT_BIT) := by omega
    have h4 : OFF_CTR_HT_BIT + 23 * l.val + i < OFF_CTR_FTS_BIT := by
      have := l.isLt; simp [OFF_CTR_FTS_BIT, D_LAYERS] at *; omega
    have hdiv : (OFF_CTR_HT_BIT + 23 * l.val + i - OFF_CTR_HT_BIT) / 23 = l.val := by omega
    have hmod : (OFF_CTR_HT_BIT + 23 * l.val + i - OFF_CTR_HT_BIT) % 23 = i := by omega
    rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]; dsimp only
    rw [hdiv, hmod, dif_pos l.isLt]
  have hfts : (encodeSig p).extractLsb' OFF_CTR_FTS_BIT 25 = p.ctrFts := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    have hlt : OFF_CTR_FTS_BIT + i < 8 * S_BYTES := by
      simp [OFF_CTR_FTS_BIT, OFF_CTR_HT_BIT, OFF_HI, HI_BITS, D_LAYERS, S_BYTES]; omega
    rw [getLsbD_encodeSig _ _ hlt]
    unfold sigBit
    have h1 : ¬ (OFF_CTR_FTS_BIT + i < 128) := by
      simp [OFF_CTR_FTS_BIT, OFF_CTR_HT_BIT, OFF_HI, HI_BITS, D_LAYERS]; omega
    have h2 : ¬ (OFF_CTR_FTS_BIT + i < 8 * OFF_HI) := by
      simp [OFF_CTR_FTS_BIT, OFF_CTR_HT_BIT, HI_BITS, D_LAYERS]; omega
    have h3 : ¬ (OFF_CTR_FTS_BIT + i < OFF_CTR_HT_BIT) := by
      simp [OFF_CTR_FTS_BIT, D_LAYERS]; omega
    have h4 : ¬ (OFF_CTR_FTS_BIT + i < OFF_CTR_FTS_BIT) := by omega
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
    exact congrArg p.ctrFts.getLsbD (by omega)
  cases p
  dsimp only at hr hnodes hhi hht hfts
  rw [hr, hnodes, hhi, hht, hfts]

theorem encodeSig_of_decodeSig {sig : Bytes S_BYTES} {p : ParsedSig}
    (h : decodeSig sig = some p) : encodeSig p = sig := by
  unfold decodeSig at h
  injection h with hp
  subst hp
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_encodeSig _ _ hi]
  unfold sigBit
  by_cases h1 : i < 128
  · simp [h1]
  · by_cases h2 : i < 8 * OFF_HI
    · have hk : (i - 128) / 128 < TOTAL_NODES := by simp [OFF_HI, TOTAL_NODES] at *; omega
      have hb : (i - 128) % 128 < 128 := Nat.mod_lt _ (by decide)
      have heq : 8 * (OFF_NODES + 16 * ((i - 128) / 128)) + (i - 128) % 128 = i := by
        simp [OFF_NODES]; omega
      simp [h1, h2, hk, hb, heq]
    · by_cases h3 : i < OFF_CTR_HT_BIT
      · have hb : i - 8 * OFF_HI < HI_BITS := by simp [OFF_CTR_HT_BIT] at h3; omega
        have heq : 8 * OFF_HI + (i - 8 * OFF_HI) = i := by omega
        simp [h1, h2, h3, hb, heq]
      · by_cases h4 : i < OFF_CTR_FTS_BIT
        · have hl : (i - OFF_CTR_HT_BIT) / 23 < D_LAYERS := by
            simp [OFF_CTR_FTS_BIT, D_LAYERS] at *; omega
          have hb : (i - OFF_CTR_HT_BIT) % 23 < 23 := Nat.mod_lt _ (by decide)
          have heq : OFF_CTR_HT_BIT + 23 * ((i - OFF_CTR_HT_BIT) / 23) + (i - OFF_CTR_HT_BIT) % 23 = i := by
            omega
          simp [h1, h2, h3, h4, hl, hb, heq]
        · have hb : i - OFF_CTR_FTS_BIT < 25 := by
            simp [OFF_CTR_FTS_BIT, OFF_CTR_HT_BIT, OFF_HI, HI_BITS, D_LAYERS, S_BYTES] at *; omega
          have heq : OFF_CTR_FTS_BIT + (i - OFF_CTR_FTS_BIT) = i := by omega
          simp [h1, h2, h3, h4, hb, heq]

theorem decodeSig_inj {s1 s2 : Bytes S_BYTES} {p : ParsedSig}
    (h1 : decodeSig s1 = some p) (h2 : decodeSig s2 = some p) : s1 = s2 := by
  rw [← encodeSig_of_decodeSig h1, encodeSig_of_decodeSig h2]

/-! ### Bipartite Hi-Bit Packing, Unpacking, and Non-Malleability Helpers -/

/-- Number of chain indices `< n` whose verifier digit `vf c` is even (odd start step `maxStep - vf c`). -/
def oddPrefix (vf : Nat → Nat) (n : Nat) : Nat :=
  ((Finset.range n).filter fun c => vf c % 2 = 0).card

/-- Check that all unused chain hi-bit slots `[hiBase + oddCnt .. hiBase + hiCap - 1]` are zero. -/
def checkHiZero (hiBits : BitVec HI_BITS) (hiBase oddCnt hiCap : Nat) : Bool :=
  (List.range (hiCap - oddCnt)).all fun k => !hiBits.getLsbD (hiBase + oddCnt + k)

/-- Extract the 4 odd-level (`1, 3, 5, 7`) high bits of an auth path of length `≥ 8`. -/
def packAuthHi (auth : List Node) : List Bool :=
  (List.range 4).map fun t => nodeHi (auth.getD (2 * t + 1) 0)

/-- Extract the high bits of odd-start chains (`vf ci % 2 = 0`), zero-padded to `hiCap`. -/
def packChainHi (vf : Nat → Nat) (chains : List Node) (hiCap : Nat) : List Bool :=
  let raw := ((List.range chains.length).filter fun ci => decide (vf ci % 2 = 0)).map
    fun ci => nodeHi (chains.getD ci 0)
  raw ++ List.replicate (hiCap - raw.length) false

/-- Unpack `len` chain nodes starting at `sigBase`, reading sequential hi-bits from `hiBase`
    only for chains with even `vf ci` (odd start step `maxStep - vf ci`). -/
def unpackChains (nodeLo : Fin TOTAL_NODES → BitVec 128) (hiBits : BitVec HI_BITS)
    (sigBase hiBase len : Nat) (vf : Nat → Nat) : List Node :=
  (List.range len).map fun ci =>
    let lo := if h : sigBase + ci < TOTAL_NODES then nodeLo ⟨sigBase + ci, h⟩ else 0
    let hi := if vf ci % 2 = 0 then hiBits.getLsbD (hiBase + oddPrefix vf ci) else false
    mkNode lo hi

/-- Unpack `height` auth-path nodes starting at `sigBase`, reading hi-bits from `authHiBase`
    only for odd levels `lvl ∈ {1, 3, 5, 7}` (`bit = authHiBase + lvl / 2`). -/
def unpackAuth (nodeLo : Fin TOTAL_NODES → BitVec 128) (hiBits : BitVec HI_BITS)
    (sigBase authHiBase height : Nat) : List Node :=
  (List.range height).map fun lvl =>
    let lo := if h : sigBase + lvl < TOTAL_NODES then nodeLo ⟨sigBase + lvl, h⟩ else 0
    let hi := if lvl % 2 = 1 then hiBits.getLsbD (authHiBase + lvl / 2) else false
    mkNode lo hi

theorem checkHiZero_iff (hiBits : BitVec HI_BITS) (hiBase oddCnt hiCap : Nat) :
    checkHiZero hiBits hiBase oddCnt hiCap = true ↔
      ∀ k, oddCnt ≤ k → k < hiCap → hiBits.getLsbD (hiBase + k) = false := by
  unfold checkHiZero
  rw [List.all_eq_true]
  constructor
  · intro h k hk1 hk2
    have hmem : k - oddCnt ∈ List.range (hiCap - oddCnt) := List.mem_range.mpr (by omega)
    have hb := h (k - oddCnt) hmem
    have hadd : hiBase + oddCnt + (k - oddCnt) = hiBase + k := by omega
    rw [hadd] at hb
    simpa using hb
  · intro h x hx
    have hxlt : x < hiCap - oddCnt := List.mem_range.mp hx
    have h0 := h (oddCnt + x) (by omega) (by omega)
    have hadd : hiBase + oddCnt + x = hiBase + (oddCnt + x) := by omega
    rw [hadd, h0]; rfl

theorem oddPrefix_succ (vf : Nat → Nat) (n : Nat) :
    oddPrefix vf (n + 1) = oddPrefix vf n + if vf n % 2 = 0 then 1 else 0 := by
  unfold oddPrefix
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · omega

theorem exists_oddPrefix_eq (vf : Nat → Nat) :
    ∀ len k, k < oddPrefix vf len → ∃ ci < len, vf ci % 2 = 0 ∧ oddPrefix vf ci = k := by
  intro len
  induction len with
  | zero => intro k hk; simp [oddPrefix] at hk
  | succ len ih =>
    intro k hk
    rw [oddPrefix_succ] at hk
    by_cases hlt : k < oddPrefix vf len
    · obtain ⟨ci, hci, hev, heq⟩ := ih k hlt
      exact ⟨ci, by omega, hev, heq⟩
    · split_ifs at hk with hlen
      · exact ⟨len, by omega, hlen, by omega⟩
      · omega

theorem oddPrefix_lt_of_even (vf : Nat → Nat) {ci len : Nat} (hci : ci < len) (hev : vf ci % 2 = 0) :
    oddPrefix vf ci < oddPrefix vf len := by
  unfold oddPrefix
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨by omega, hx.2⟩
  · intro heq
    have hmem : ci ∈ (Finset.range len).filter (fun c => vf c % 2 = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hci, hev⟩
    rw [← heq] at hmem
    simp at hmem

theorem filter_range_length_eq_oddPrefix (vf : Nat → Nat) (n : Nat) :
    ((List.range n).filter fun ci => decide (vf ci % 2 = 0)).length = oddPrefix vf n := by
  induction n with
  | zero => simp [oddPrefix]
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, oddPrefix_succ]
    by_cases h : vf n % 2 = 0 <;> simp [h]

private theorem getD_append_left {α : Type} [Inhabited α] (l1 l2 : List α) (i : Nat) (d : α)
    (hi : i < l1.length) : (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_right {α : Type} [Inhabited α] (l1 l2 : List α) (i : Nat) (d : α)
    (hi : l1.length ≤ i) : (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem filter_range_getD_oddPrefix (vf : Nat → Nat) :
    ∀ n ci, ci < n → vf ci % 2 = 0 →
      ((List.range n).filter fun c => decide (vf c % 2 = 0)).getD (oddPrefix vf ci) 0 = ci := by
  intro n
  induction n with
  | zero => intro ci hci; omega
  | succ n ih =>
    intro ci hci hev
    rw [List.range_succ, List.filter_append]
    by_cases hlt : ci < n
    · have hidx : oddPrefix vf ci < ((List.range n).filter fun c => decide (vf c % 2 = 0)).length := by
        rw [filter_range_length_eq_oddPrefix]
        exact oddPrefix_lt_of_even vf hlt hev
      rw [getD_append_left _ _ _ _ hidx]
      exact ih ci hlt hev
    · have heq : ci = n := by omega
      subst heq
      have hlen : ((List.range ci).filter fun c => decide (vf c % 2 = 0)).length = oddPrefix vf ci :=
        filter_range_length_eq_oddPrefix vf ci
      rw [getD_append_right _ _ _ _ (le_of_eq hlen), hlen, Nat.sub_self]
      simp [hev]

theorem packAuthHi_length (auth : List Node) : (packAuthHi auth).length = 4 := by
  simp [packAuthHi]

theorem packAuthHi_getD (auth : List Node) {t : Nat} (ht : t < 4) :
    (packAuthHi auth).getD t false = nodeHi (auth.getD (2 * t + 1) 0) := by
  simp [packAuthHi, List.getD_eq_getElem?_getD, ht]

theorem packChainHi_length (vf : Nat → Nat) (chains : List Node) (hiCap : Nat)
    (hle : oddPrefix vf chains.length ≤ hiCap) :
    (packChainHi vf chains hiCap).length = hiCap := by
  unfold packChainHi
  simp only [List.length_append, List.length_map, List.length_replicate,
    filter_range_length_eq_oddPrefix]
  omega

theorem packChainHi_getD_even (vf : Nat → Nat) (chains : List Node) (hiCap : Nat)
    {ci : Nat} (hci : ci < chains.length) (hev : vf ci % 2 = 0) :
    (packChainHi vf chains hiCap).getD (oddPrefix vf ci) false = nodeHi (chains.getD ci 0) := by
  unfold packChainHi
  set filtered := (List.range chains.length).filter fun c => decide (vf c % 2 = 0)
  have hlt : oddPrefix vf ci < filtered.length := by
    change oddPrefix vf ci < ((List.range chains.length).filter fun c => decide (vf c % 2 = 0)).length
    rw [filter_range_length_eq_oddPrefix]
    exact oddPrefix_lt_of_even vf hci hev
  rw [getD_append_left _ _ _ _ (by simp [hlt])]
  have hget : filtered[oddPrefix vf ci]'hlt = ci := by
    have h := filter_range_getD_oddPrefix vf chains.length ci hci hev
    simpa [filtered, List.getD_eq_getElem?_getD, hlt] using h
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt,
    Option.map_some, Option.getD_some, hget]

theorem packChainHi_getD_unused (vf : Nat → Nat) (chains : List Node) (hiCap : Nat)
    {k : Nat} (hk1 : oddPrefix vf chains.length ≤ k) (hk2 : k < hiCap) :
    (packChainHi vf chains hiCap).getD k false = false := by
  unfold packChainHi
  have hlen : (((List.range chains.length).filter fun c => decide (vf c % 2 = 0)).map
      fun ci => nodeHi (chains.getD ci 0)).length = oddPrefix vf chains.length := by
    simp [filter_range_length_eq_oddPrefix]
  rw [getD_append_right _ _ _ _ (by omega), hlen]
  simp [List.getD_eq_getElem?_getD, show k - oddPrefix vf chains.length < hiCap - oddPrefix vf chains.length by omega]

theorem unpackChains_length (nodeLo : Fin TOTAL_NODES → BitVec 128) (hiBits : BitVec HI_BITS)
    (sigBase hiBase len : Nat) (vf : Nat → Nat) :
    (unpackChains nodeLo hiBits sigBase hiBase len vf).length = len := by
  simp [unpackChains]

theorem unpackAuth_length (nodeLo : Fin TOTAL_NODES → BitVec 128) (hiBits : BitVec HI_BITS)
    (sigBase authHiBase height : Nat) :
    (unpackAuth nodeLo hiBits sigBase authHiBase height).length = height := by
  simp [unpackAuth]

theorem unpackChains_getElem (nodeLo : Fin TOTAL_NODES → BitVec 128) (hiBits : BitVec HI_BITS)
    (sigBase hiBase len : Nat) (vf : Nat → Nat) {ci : Nat} (hci : ci < len)
    (hbound : sigBase + ci < TOTAL_NODES) :
    (unpackChains nodeLo hiBits sigBase hiBase len vf)[ci]'(by simp [unpackChains, hci]) =
      mkNode (nodeLo ⟨sigBase + ci, hbound⟩)
        (if vf ci % 2 = 0 then hiBits.getLsbD (hiBase + oddPrefix vf ci) else false) := by
  simp [unpackChains, hbound]

theorem unpackAuth_getElem (nodeLo : Fin TOTAL_NODES → BitVec 128) (hiBits : BitVec HI_BITS)
    (sigBase authHiBase height : Nat) {lvl : Nat} (hlvl : lvl < height)
    (hbound : sigBase + lvl < TOTAL_NODES) :
    (unpackAuth nodeLo hiBits sigBase authHiBase height)[lvl]'(by simp [unpackAuth, hlvl]) =
      mkNode (nodeLo ⟨sigBase + lvl, hbound⟩)
        (if lvl % 2 = 1 then hiBits.getLsbD (authHiBase + lvl / 2) else false) := by
  simp [unpackAuth, hbound]

/-! ### Ideal `OracleComp HashSpec` Primitives -/

def hQuery (q : Query) : OracleComp HashSpec (BitVec 256) := HashSpec.query q

/-- Apply `steps` bipartite chain steps starting from `start` on `nd`:
    step `k → k + 1` outputs a 129-bit node when `(k + 1)` is odd and 128-bit (`hi = false`) when even. -/
def chainM (isWct : Bool) (layer tree leaf chain : Nat) :
    Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, nd => pure nd
  | start, steps + 1, nd => do
      let ans ← hQuery (wireF isWct layer tree leaf chain start nd)
      chainM isWct layer tree leaf chain (start + 1) steps (ansNodeParity ((start + 1) % 2 == 1) ans)

theorem chainM_add (isWct : Bool) (layer tree leaf chain : Nat) :
    ∀ s1 s2 start nd,
      (do let mid ← chainM isWct layer tree leaf chain start s1 nd
          chainM isWct layer tree leaf chain (start + s1) s2 mid) =
      chainM isWct layer tree leaf chain start (s1 + s2) nd := by
  intro s1
  induction s1 with
  | zero => intro s2 start nd; simp [chainM]
  | succ s1 ih =>
    intro s2 start nd
    rw [show s1 + 1 + s2 = (s1 + s2) + 1 by omega]
    simp only [chainM, bind_assoc]
    congr 1; funext ans
    rw [show start + (s1 + 1) = (start + 1) + s1 by omega]
    exact ih s2 (start + 1) (ansNodeParity ((start + 1) % 2 == 1) ans)

@[simp] theorem evalWithAnswerFn_hQuery (h : Hash) (q : Query) :
    evalWithAnswerFn h (hQuery q) = h q := rfl

theorem nodeHi_eval_chainM_even (h : Hash) (isWct : Bool) (layer tree leaf chain : Nat) :
    ∀ steps start nd,
      (start % 2 = 0 → nodeHi nd = false) →
      (start + steps) % 2 = 0 →
      nodeHi (evalWithAnswerFn h (chainM isWct layer tree leaf chain start steps nd)) = false := by
  intro steps
  induction steps with
  | zero =>
    intro start nd hnd hev
    simp only [chainM, evalWithAnswerFn_pure]
    exact hnd (by omega)
  | succ steps ih =>
    intro start nd _ hev
    simp only [chainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    apply ih (start + 1) _ ?_ (by omega)
    intro hpar
    have hb : ((start + 1) % 2 == 1) = false := by
      simp [hpar]
    rw [hb]
    exact nodeHi_ansNodeParity_false _

/-- Run one chain and optionally save the intermediate node at step `maxStep - vf ci`. -/
def chainWithSave (isWct : Bool) (layer tree leaf ci maxStep : Nat)
    (saveV : Option (Nat → Nat)) (s : Node) : OracleComp HashSpec (Node × Option Node) :=
  match saveV with
  | none => do
      let e ← chainM isWct layer tree leaf ci 0 maxStep s
      pure (e, none)
  | some vf => do
      let v := vf ci
      let st := maxStep - v
      let mid ← chainM isWct layer tree leaf ci 0 st s
      let e ← chainM isWct layer tree leaf ci st v mid
      pure (e, some mid)

/-- Compute all `L` chains of one leaf (`WCT-A: L=4, W=32`; `WCT-B: L=5, W=24`; `HT: L=20, W=72`),
    returning raw 256-bit `leafAns` and optionally saved intermediate nodes. -/
def leafM (isWct : Bool) (skSeed : BitVec 128) (layer tree leaf : Nat)
    (saveV : Option (Nat → Nat)) : OracleComp HashSpec (BitVec 256 × List Node) := do
  let L := treeL isWct layer
  let maxStep := treeMaxStep isWct layer
  let numPairs := (L + 1) / 2
  let rec goPairs (pair : Nat) (rem : Nat) (ends saved : List Node) :
      OracleComp HashSpec (List Node × List Node) :=
    match rem with
    | 0 => pure (ends.reverse, saved.reverse)
    | rem + 1 => do
        let ans ← hQuery (wirePrf isWct layer tree leaf pair skSeed)
        let s0 := seedNode (ans.extractLsb' 0 128)
        let s1 := seedNode (ans.extractLsb' 128 128)
        let (e0, sv0) ← chainWithSave isWct layer tree leaf (2 * pair) maxStep saveV s0
        let ends1 := e0 :: ends
        let saved1 := match sv0 with | some nd => nd :: saved | none => saved
        if 2 * pair + 1 < L then do
          let (e1, sv1) ← chainWithSave isWct layer tree leaf (2 * pair + 1) maxStep saveV s1
          let ends2 := e1 :: ends1
          let saved2 := match sv1 with | some nd => nd :: saved1 | none => saved1
          goPairs (pair + 1) rem ends2 saved2
        else
          goPairs (pair + 1) rem ends1 saved1
  let (endpoints, saved) ← goPairs 0 numPairs [] []
  let leafAns ← hQuery (if isWct then wireWctLeaf layer tree leaf endpoints
                        else wireWotsLeaf layer tree leaf endpoints)
  pure (leafAns, saved)

/-- Post-order recursive bipartite Merkle treehash returning raw 256-bit `rootRaw`,
    `authPath` (129b on odd levels `1,3,5,7`, 128b on even levels `0,2,4,6,8`), and `savedChains`. -/
def treehashM (isWct : Bool) (skSeed : BitVec 128) (layer tree : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) :
    Nat → Nat → OracleComp HashSpec (BitVec 256 × List Node × List Node)
  | 0, base => do
      let sv := match targetLeaf with
        | some tl => if tl = base then saveV else none
        | none => none
      let (leafAns, saved) ← leafM isWct skSeed layer tree base sv
      pure (leafAns, [], saved)
  | h + 1, base => do
      let (leftRaw, authL, svL) ← treehashM isWct skSeed layer tree targetLeaf saveV h (2 * base)
      let (rightRaw, authR, svR) ← treehashM isWct skSeed layer tree targetLeaf saveV h (2 * base + 1)
      let left := ansNodeParity (h % 2 == 1) leftRaw
      let right := ansNodeParity (h % 2 == 1) rightRaw
      let ans ← hQuery (wireH isWct layer tree base (h + 1) left right)
      match targetLeaf with
      | none => pure (ans, [], [])
      | some tl =>
          if tl / 2 ^ h = 2 * base then
            pure (ans, authL ++ [right], svL)
          else if tl / 2 ^ h = 2 * base + 1 then
            pure (ans, authR ++ [left], svR)
          else
            pure (ans, [], [])

/-- Generic fresh-counter search loop (exact match to RV64IM search loops). -/
def searchLoop {β : Type} (inputs : Nat → Query) (decode : BitVec 256 → Option β) :
    Nat → Nat → OracleComp HashSpec (Option (Nat × β))
  | 0, _ => pure none
  | fuel + 1, ctr => do
      let ans ← hQuery (inputs ctr)
      match decode ans with
      | some v => pure (some (ctr, v))
      | none => searchLoop inputs decode fuel (ctr + 1)

/-- Climb `auth` path bottom-to-top from leaf `(leafIdx, curRaw)`, returning raw 256-bit root. -/
def authClimbM (isWct : Bool) (layer tree : Nat) :
    Nat → Nat → BitVec 256 → List Node → OracleComp HashSpec (BitVec 256)
  | _, _, curRaw, [] => pure curRaw
  | lvl, nidx, curRaw, sib :: rest => do
      let cur := ansNodeParity (lvl % 2 == 1) curRaw
      let (left, right) := if nidx % 2 = 0 then (cur, sib) else (sib, cur)
      let ans ← hQuery (wireH isWct layer tree (nidx / 2) (lvl + 1) left right)
      authClimbM isWct layer tree (lvl + 1) (nidx / 2) ans rest

/-- Verify one WCT or HT leaf + auth path, returning raw 256-bit root. -/
def verifyTreeM (isWct : Bool) (layer tree leaf _height : Nat)
    (vf : Nat → Nat) (chains auth : List Node) : OracleComp HashSpec (BitVec 256) := do
  let maxStep := treeMaxStep isWct layer
  let rec goChains (ci : Nat) (cs : List Node) (acc : List Node) : OracleComp HashSpec (List Node) :=
    match cs with
    | [] => pure acc.reverse
    | nd :: rest => do
        let v := vf ci
        let e ← chainM isWct layer tree leaf ci (maxStep - v) v nd
        goChains (ci + 1) rest (e :: acc)
  let endpoints ← goChains 0 chains []
  let leafAns ← hQuery (if isWct then wireWctLeaf layer tree leaf endpoints
                        else wireWotsLeaf layer tree leaf endpoints)
  authClimbM isWct layer tree 0 leaf leafAns auth

/-! ### Top-Level Ideal `keygen`, `sign`, `verify` -/

def skPrfOf (sk : SecretKey) : BitVec 128 := sk.extractLsb' 0 128
def skSeedOf (sk : SecretKey) : BitVec 128 := sk.extractLsb' 128 128

def keygenIdeal (sk : SecretKey) : OracleComp HashSpec (Option PublicKey) := do
  let (topRaw, _, _) ← treehashM false (skSeedOf sk) 4 0 none none (htHeight 4) 0
  pure (some (topRaw.extractLsb' 0 128))

def signWctLoop (skSeed : BitVec 128) (pos : Nat) (coords : (j : Fin 5) → Fin 512 × Fin (wctM j.val)) :
    Nat → List Node → List Node → List Bool → List Bool →
    OracleComp HashSpec (List Node × List Node × List Bool × List Bool)
  | 0, roots, sigNodes, authHi, chainHi => pure (roots.reverse, sigNodes, authHi, chainHi)
  | rem + 1, roots, sigNodes, authHi, chainHi => do
      let j := WCT_K - (rem + 1)
      let (child, rank) := coords ⟨j, by dsimp only [j]; unfold WCT_K; omega⟩
      let vf := wctUnrankFun j rank
      let (rawRootJ, authJ, chainsJ) ← treehashM true skSeed j pos (some child.val) (some vf) WCT_HC 0
      signWctLoop skSeed pos coords rem
        (ansNode rawRootJ :: roots)
        (sigNodes ++ chainsJ ++ authJ)
        (authHi ++ packAuthHi authJ)
        (chainHi ++ packChainHi vf chainsJ (wctHiCap j))

def signHtLoop (skSeed : BitVec 128) :
    Nat → Nat → BitVec 256 → List Node → List Bool → List Bool → List (BitVec 23) →
    OracleComp HashSpec (Option (List Node × List Bool × List Bool × List (BitVec 23)))
  | 0, _, _, sigNodes, authHi, chainHi, ctrs => pure (some (sigNodes, authHi, chainHi, ctrs.reverse))
  | rem + 1, remPos, curRoot, sigNodes, authHi, chainHi, ctrs => do
      let l := D_LAYERS - (rem + 1)
      let hl := htHeight l
      let leaf := remPos % 2 ^ hl
      let tree := remPos / 2 ^ hl
      let found ← searchLoop (fun c => wireHWots l tree leaf c curRoot) (decodeWots l) M_WOTS 0
      match found with
      | none => pure none
      | some (ctrL, vHt) => do
          let vf : Nat → Nat := fun ci => if h : ci < HT_L then (vHt ⟨ci, h⟩).val else 0
          let (nextRoot, authL, chainsL) ← treehashM false skSeed l tree (some leaf) (some vf) hl 0
          signHtLoop skSeed rem tree nextRoot
            (sigNodes ++ chainsL ++ authL)
            (authHi ++ packAuthHi authL)
            (chainHi ++ packChainHi vf chainsL (htHiCap l))
            (BitVec.ofNat 23 ctrL :: ctrs)

def signIdeal (input : SecretKey × Message) : OracleComp HashSpec (Option (Bytes S_BYTES)) := do
  let (sk, msg) := input
  let skPrf := skPrfOf sk
  let skSeed := skSeedOf sk
  let rAns ← hQuery (wirePrfMsg skPrf msg)
  let r := rAns.extractLsb' 0 128
  let found ← searchLoop (fun c => wireHMsg c r msg) decodeHMsg M_FTS 0
  match found with
  | none => pure none
  | some (ctrFts, (posBv, coords)) => do
      let pos := posBv.toNat
      let (treeRoots, wctSigNodes, wctAuthHi, wctChainHi) ← signWctLoop skSeed pos coords WCT_K [] [] [] []
      let frAns ← hQuery (wireForestRoot pos treeRoots)
      let htRes ← signHtLoop skSeed D_LAYERS pos frAns wctSigNodes [] [] []
      match htRes with
      | none => pure none
      | some (allNodes, htAuthHi, htChainHi, ctrsHt) =>
          let allHi := wctAuthHi ++ htAuthHi ++ wctChainHi ++ htChainHi
          let p : ParsedSig := {
            r      := r
            nodeLo := fun k => nodeLo (allNodes.getD k.val 0)
            hiBits := bitVecOfFn HI_BITS (fun i => allHi.getD i false)
            ctrsHt := fun l => ctrsHt.getD l.val 0
            ctrFts := BitVec.ofNat 25 ctrFts
          }
          pure (some (encodeSig p))

def verifyWctLoop (pos : Nat) (coords : (j : Fin 5) → Fin 512 × Fin (wctM j.val))
    (nodeLo : Fin TOTAL_NODES → BitVec 128) (hiBits : BitVec HI_BITS) :
    Nat → List Node → OracleComp HashSpec (Option (List Node))
  | 0, roots => pure (some roots.reverse)
  | rem + 1, roots => do
      let j := WCT_K - (rem + 1)
      let (child, rank) := coords ⟨j, by dsimp only [j]; unfold WCT_K; omega⟩
      let vf := wctUnrankFun j rank
      let lc := wctLc j
      if checkHiZero hiBits (wctChainHiBase j) (oddPrefix vf lc) (wctHiCap j) then
        let base := wctSigBase j
        let chains := unpackChains nodeLo hiBits base (wctChainHiBase j) lc vf
        let auth := unpackAuth nodeLo hiBits (base + lc) (wctAuthHiBase j) WCT_HC
        let rawRootJ ← verifyTreeM true j pos child.val WCT_HC vf chains auth
        verifyWctLoop pos coords nodeLo hiBits rem (ansNode rawRootJ :: roots)
      else
        pure none

def verifyHtLoop (nodeLo : Fin TOTAL_NODES → BitVec 128) (hiBits : BitVec HI_BITS)
    (ctrsHt : Fin D_LAYERS → BitVec 23) :
    Nat → Nat → BitVec 256 → OracleComp HashSpec (Option (BitVec 256))
  | 0, _, curRoot => pure (some curRoot)
  | rem + 1, remPos, curRoot => do
      let l := D_LAYERS - (rem + 1)
      let hl := htHeight l
      let leaf := remPos % 2 ^ hl
      let tree := remPos / 2 ^ hl
      let ctrL := (ctrsHt ⟨l, by dsimp only [l]; unfold D_LAYERS; omega⟩).toNat
      let wAns ← hQuery (wireHWots l tree leaf ctrL curRoot)
      match decodeWots l wAns with
      | none => pure none
      | some vHt =>
          let vf : Nat → Nat := fun ci => if h : ci < HT_L then (vHt ⟨ci, h⟩).val else 0
          if checkHiZero hiBits (htChainHiBase l) (oddPrefix vf HT_L) (htHiCap l) then
            let base := htSigBase l
            let chains := unpackChains nodeLo hiBits base (htChainHiBase l) HT_L vf
            let auth := unpackAuth nodeLo hiBits (base + HT_L) (htAuthHiBase l) hl
            let nextRoot ← verifyTreeM false l tree leaf hl vf chains auth
            verifyHtLoop nodeLo hiBits ctrsHt rem tree nextRoot
          else
            pure none

def verifyIdeal (input : Message × PublicKey × Bytes S_BYTES) : OracleComp HashSpec (Option Unit) := do
  let (msg, pk, sig) := input
  match decodeSig sig with
  | none => pure none
  | some p => do
      let mAns ← hQuery (wireHMsg p.ctrFts.toNat p.r msg)
      match decodeHMsg mAns with
      | none => pure none
      | some (posBv, coords) => do
          let pos := posBv.toNat
          match ← verifyWctLoop pos coords p.nodeLo p.hiBits WCT_K [] with
          | none => pure none
          | some treeRoots => do
              let frAns ← hQuery (wireForestRoot pos treeRoots)
              match ← verifyHtLoop p.nodeLo p.hiBits p.ctrsHt D_LAYERS pos frAns with
              | none => pure none
              | some topRaw =>
                  if topRaw.extractLsb' 0 128 = pk then pure (some ()) else pure none

/-- Unified ideal entry point matching `ShrincsGolf.Program`. -/
def idealProgram : (p : Program) → Input wct5Sizes p → OracleComp HashSpec (Option (Output wct5Sizes p))
  | .keygen, sk => keygenIdeal sk
  | .sign, input => signIdeal input
  | .verify, input => verifyIdeal input

/-! ### Exact Block-Counting Function on `OracleComp HashSpec` -/

/-- Exact total 64-byte compressions (blocks) spent along a fixed-hash execution. -/
def compBlocks {α : Type} (h : Hash) (p : OracleComp HashSpec α) : Nat :=
  OracleComp.construct (fun _ => 0) (fun q _ next => q.blocks + next (h q)) p

@[simp] theorem compBlocks_pure {α : Type} (h : Hash) (a : α) :
    compBlocks h (pure a) = 0 := rfl

theorem compBlocks_bind {α β : Type} (h : Hash) (p : OracleComp HashSpec α)
    (k : α → OracleComp HashSpec β) :
    compBlocks h (p >>= k) = compBlocks h p + compBlocks h (k (evalWithAnswerFn h p)) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [compBlocks]
  | query_bind q f ih =>
    rw [bind_assoc, evalWithAnswerFn_bind]
    change q.blocks + compBlocks h (f (h q) >>= k) =
      (q.blocks + compBlocks h (f (h q))) + compBlocks h (k (evalWithAnswerFn h (f (h q))))
    rw [ih, Nat.add_assoc]

theorem compBlocks_hQuery (h : Hash) (q : Query) :
    compBlocks h (hQuery q) = q.blocks := by
  change q.blocks + 0 = q.blocks; omega

theorem compBlocks_chainM (h : Hash) (isWct : Bool) (layer tree leaf chain : Nat) :
    ∀ steps start nd,
      compBlocks h (chainM isWct layer tree leaf chain start steps nd) = steps := by
  intro steps
  induction steps with
  | zero => intro _ _; simp [chainM]
  | succ steps ih =>
    intro start nd
    simp only [chainM, compBlocks_bind, compBlocks_hQuery, blocks_wireF, ih]
    omega

theorem compBlocks_authClimbM (h : Hash) (isWct : Bool) (layer tree : Nat) :
    ∀ auth lvl nidx curRaw,
      compBlocks h (authClimbM isWct layer tree lvl nidx curRaw auth) = auth.length := by
  intro auth
  induction auth with
  | nil => intro _ _ _; simp [authClimbM]
  | cons sib rest ih =>
    intro lvl nidx curRaw
    simp only [authClimbM, compBlocks_bind, compBlocks_hQuery, blocks_wireH, ih, List.length_cons]
    omega

theorem compBlocks_verifyTreeM (h : Hash) (isWct : Bool) (layer tree leaf height : Nat)
    (vf : Nat → Nat) (chains auth : List Node) :
    compBlocks h (verifyTreeM isWct layer tree leaf height vf chains auth) =
      (∑ i ∈ Finset.range chains.length, vf i) + (if isWct then 2 else 6) + auth.length := by
  unfold verifyTreeM
  rw [compBlocks_bind]
  have hgo : ∀ (cs : List Node) (ci : Nat) (acc : List Node),
      compBlocks h (verifyTreeM.goChains isWct layer tree leaf vf (treeMaxStep isWct layer) ci cs acc) =
        ∑ i ∈ Finset.range cs.length, vf (ci + i) := by
    intro cs
    induction cs with
    | nil => intro _ _; simp [verifyTreeM.goChains]
    | cons nd rest ih =>
      intro ci acc
      simp only [verifyTreeM.goChains, compBlocks_bind, compBlocks_chainM, ih,
        List.length_cons, Finset.sum_range_succ', Nat.add_zero]
      have hsh : (∑ k ∈ Finset.range rest.length, vf (ci + 1 + k)) =
          ∑ k ∈ Finset.range rest.length, vf (ci + (k + 1)) := by
        apply Finset.sum_congr rfl; intro k _; rw [show ci + 1 + k = ci + (k + 1) by omega]
      rw [hsh]; omega
  rw [hgo chains 0 []]
  simp only [Nat.zero_add, compBlocks_bind, compBlocks_hQuery, compBlocks_authClimbM]
  cases isWct <;> simp [Nat.add_assoc]

private theorem sum_range_dite_fin {n : Nat} (f : Fin n → Nat) :
    (∑ i ∈ Finset.range n, if h : i < n then f ⟨i, h⟩ else 0) = ∑ i : Fin n, f i := by
  symm
  have h1 : (∑ i : Fin n, f i) = ∑ i : Fin n, (if h : i.val < n then f ⟨i.val, h⟩ else 0) :=
    Finset.sum_congr rfl (fun i _ => by simp)
  rw [h1, Fin.sum_univ_eq_sum_range (fun i => if h : i < n then f ⟨i, h⟩ else 0) n]

def wctVerRemBlocks : Nat → Nat
  | 0 => 0
  | rem + 1 => (wctVc (WCT_K - (rem + 1)) + 2 + WCT_HC) + wctVerRemBlocks rem

def htVerRemBlocks : Nat → Nat
  | 0 => 0
  | rem + 1 => (1 + htV (D_LAYERS - (rem + 1)) + 6 + htHeight (D_LAYERS - (rem + 1))) + htVerRemBlocks rem

theorem compBlocks_verifyIdeal_le (h : Hash) (input : Message × PublicKey × Bytes S_BYTES) :
    compBlocks h (verifyIdeal input) ≤ VERIFY_MAX_BLOCKS := by
  rcases input with ⟨msg, pk, sig⟩
  unfold verifyIdeal
  dsimp only
  cases hdec : decodeSig sig with
  | none => simp [VERIFY_MAX_BLOCKS]
  | some p =>
    dsimp only
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireHMsg, evalWithAnswerFn_hQuery]
    cases hm : decodeHMsg (h (wireHMsg p.ctrFts.toNat p.r msg)) with
    | none => simp [VERIFY_MAX_BLOCKS]
    | some d =>
      rcases d with ⟨posBv, coords⟩
      dsimp only
      rw [compBlocks_bind]
      -- WCT loop blocks ≤ wctVerRemBlocks rem (`wctVerRemBlocks 5 = 246`)
      have hwct : ∀ rem roots, rem ≤ WCT_K →
          compBlocks h (verifyWctLoop posBv.toNat coords p.nodeLo p.hiBits rem roots) ≤
            wctVerRemBlocks rem := by
        intro rem
        induction rem with
        | zero => intro roots _; simp [verifyWctLoop, wctVerRemBlocks]
        | succ rem ih =>
          intro roots hrem
          simp only [verifyWctLoop, wctVerRemBlocks]
          split_ifs with hchk
          · rw [compBlocks_bind, compBlocks_verifyTreeM, unpackChains_length, unpackAuth_length]
            simp only [ite_true]
            rw [wctUnrankFun_sum]
            exact Nat.add_le_add_left (ih _ (by omega)) _
          · simp
      -- HT loop blocks ≤ htVerRemBlocks rem (`htVerRemBlocks 5 = 2558`)
      have hht : ∀ rem remPos curRoot, rem ≤ D_LAYERS →
          compBlocks h (verifyHtLoop p.nodeLo p.hiBits p.ctrsHt rem remPos curRoot) ≤
            htVerRemBlocks rem := by
        intro rem
        induction rem with
        | zero => intro _ _ _; simp [verifyHtLoop, htVerRemBlocks]
        | succ rem ih =>
          intro remPos curRoot hrem
          simp only [verifyHtLoop, htVerRemBlocks]
          rw [compBlocks_bind, compBlocks_hQuery, blocks_wireHWots, evalWithAnswerFn_hQuery]
          set l := D_LAYERS - (rem + 1)
          cases hw : decodeWots l (h (wireHWots l (remPos / 2 ^ htHeight l)
              (remPos % 2 ^ htHeight l) (p.ctrsHt ⟨l, by dsimp only [l]; unfold D_LAYERS; omega⟩).toNat curRoot)) with
          | none => simp; omega
          | some vHt =>
            dsimp only
            split_ifs with hchk
            · rw [compBlocks_bind, compBlocks_verifyTreeM, unpackChains_length, unpackAuth_length]
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hsum : (∑ i ∈ Finset.range HT_L, if hi : i < HT_L then (vHt ⟨i, hi⟩).val else 0) = htV l := by
                change (∑ i ∈ Finset.range 20, if hi : i < 20 then (vHt ⟨i, hi⟩).val else 0) = htV l
                rw [sum_range_dite_fin (fun i : Fin 20 => (vHt i).val)]
                exact ((decodeWots_some_iff l _ vHt).mp hw).2.2.2.1
              rw [hsum]
              have hih := ih (remPos / 2 ^ htHeight l)
                (evalWithAnswerFn h (verifyTreeM false l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) (htHeight l)
                  (fun ci => if h : ci < HT_L then (vHt ⟨ci, h⟩).val else 0)
                  (unpackChains p.nodeLo p.hiBits (htSigBase l) (htChainHiBase l) HT_L
                    (fun ci => if h : ci < HT_L then (vHt ⟨ci, h⟩).val else 0))
                  (unpackAuth p.nodeLo p.hiBits (htSigBase l + HT_L) (htAuthHiBase l) (htHeight l))))
                (by omega)
              dsimp only [l] at hsum hih ⊢
              omega
            · simp; omega
      have hwct5 := hwct WCT_K [] le_rfl
      have htot : 1 + (wctVerRemBlocks WCT_K + (2 + htVerRemBlocks D_LAYERS)) = VERIFY_MAX_BLOCKS := by decide
      cases evalWithAnswerFn h (verifyWctLoop posBv.toNat coords p.nodeLo p.hiBits WCT_K []) with
      | none => simp only [compBlocks_pure]; omega
      | some treeRoots =>
        rw [compBlocks_bind, compBlocks_hQuery, blocks_wireForestRoot, evalWithAnswerFn_hQuery,
            compBlocks_bind]
        have hht5 := hht D_LAYERS posBv.toNat (h (wireForestRoot posBv.toNat treeRoots)) le_rfl
        have hend : ∀ (o : Option (BitVec 256)), compBlocks h (match o with
            | none => pure none
            | some topRaw => if topRaw.extractLsb' 0 128 = pk then pure (some ()) else pure none) = 0 := by
          rintro (_ | nd) <;> simp; split_ifs <;> rfl
        rw [hend]
        omega

/-! ### Exact Block Counts for `leafM`, `treehashM`, `keygenIdeal`, `signWctLoop` -/

def leafBlocks (isWct : Bool) (layer : Nat) : Nat :=
  if isWct then (if layer < 2 then 128 else 120) else 1436

def validSaveV (isWct : Bool) (layer : Nat) (saveV : Option (Nat → Nat)) : Prop :=
  match saveV with
  | none => True
  | some vf => ∀ i < treeL isWct layer, vf i ≤ treeMaxStep isWct layer

theorem compBlocks_chainWithSave (h : Hash) (isWct : Bool) (layer tree leaf ci maxStep : Nat)
    (saveV : Option (Nat → Nat)) (s : Node)
    (hle : ∀ vf, saveV = some vf → vf ci ≤ maxStep) :
    compBlocks h (chainWithSave isWct layer tree leaf ci maxStep saveV s) = maxStep := by
  unfold chainWithSave
  cases saveV with
  | none =>
    simp only [compBlocks_bind, compBlocks_chainM, compBlocks_pure, Nat.add_zero]
  | some vf =>
    have hvle := hle vf rfl
    simp only [compBlocks_bind, compBlocks_chainM, compBlocks_pure, Nat.add_zero]
    omega

theorem compBlocks_leafM (h : Hash) (isWct : Bool) (skSeed : BitVec 128) (layer tree leaf : Nat)
    (saveV : Option (Nat → Nat)) (hsv : validSaveV isWct layer saveV) :
    compBlocks h (leafM isWct skSeed layer tree leaf saveV) = leafBlocks isWct layer := by
  unfold leafM
  dsimp only
  set L := treeL isWct layer
  set maxStep := treeMaxStep isWct layer
  have hleOf : ∀ ci, ci < L → ∀ vf, saveV = some vf → vf ci ≤ maxStep := by
    intro ci hci vf hvf; subst hvf; exact hsv ci hci
  have hgo : ∀ rem pair ends saved,
      2 * pair ≤ L → L ≤ 2 * (pair + rem) → 2 * (pair + rem) ≤ L + 1 →
      compBlocks h (leafM.goPairs isWct skSeed layer tree leaf saveV L maxStep pair rem ends saved) =
        rem + (L - 2 * pair) * maxStep := by
    intro rem
    induction rem with
    | zero =>
      intro pair ends saved h1 h2 _
      have heq : L - 2 * pair = 0 := by omega
      simp [leafM.goPairs, heq]
    | succ rem ih =>
      intro pair ends saved h1 h2 h3
      unfold leafM.goPairs
      rw [compBlocks_bind, compBlocks_hQuery, blocks_wirePrf, compBlocks_bind,
          compBlocks_chainWithSave _ _ _ _ _ _ _ _ _ (hleOf (2 * pair) (by omega))]
      by_cases hci1 : 2 * pair + 1 < L
      · simp only [hci1, ↓reduceIte]
        rw [compBlocks_bind, compBlocks_chainWithSave _ _ _ _ _ _ _ _ _ (hleOf (2 * pair + 1) hci1)]
        rw [ih (pair + 1) _ _ (by omega) (by omega) (by omega)]
        have hsub : L - 2 * pair = (L - 2 * (pair + 1)) + 2 := by omega
        rw [hsub, Nat.add_mul]
        omega
      · simp only [hci1, ↓reduceIte]
        have hrem0 : rem = 0 := by omega
        subst hrem0
        simp only [leafM.goPairs, compBlocks_pure]
        have hsub : L - 2 * pair = 1 := by omega
        rw [hsub]; omega
  rw [compBlocks_bind, hgo ((L + 1) / 2) 0 [] [] (by omega) (by omega) (by omega),
      compBlocks_bind, compBlocks_hQuery, compBlocks_pure]
  cases isWct with
  | false => simp [L, maxStep, treeL, treeMaxStep, leafBlocks, HT_L, HT_W]
  | true =>
    by_cases hl : layer < 2
    · simp [L, maxStep, treeL, treeMaxStep, leafBlocks, wctLc, wctWc, WCT_LC_A, WCT_WC_A, hl]
    · simp [L, maxStep, treeL, treeMaxStep, leafBlocks, wctLc, wctWc, WCT_LC_B, WCT_WC_B, hl]

theorem compBlocks_treehashM (h : Hash) (isWct : Bool) (skSeed : BitVec 128) (layer tree : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) (hsv : validSaveV isWct layer saveV) :
    ∀ height base,
      compBlocks h (treehashM isWct skSeed layer tree targetLeaf saveV height base) =
        2 ^ height * leafBlocks isWct layer + (2 ^ height - 1) := by
  intro height
  induction height with
  | zero =>
    intro base
    unfold treehashM
    rw [compBlocks_bind, compBlocks_pure, Nat.add_zero]
    have hsv' : validSaveV isWct layer (match targetLeaf with | some tl => if tl = base then saveV else none | none => none) := by
      cases targetLeaf with
      | none => trivial
      | some tl =>
        by_cases hEq : tl = base
        · simp only [hEq, ↓reduceIte]; exact hsv
        · simp only [hEq, ↓reduceIte]; trivial
    rw [compBlocks_leafM h isWct skSeed layer tree base _ hsv']
    simp
  | succ height ih =>
    intro base
    unfold treehashM
    rw [compBlocks_bind, ih (2 * base), compBlocks_bind, ih (2 * base + 1),
        compBlocks_bind, compBlocks_hQuery, blocks_wireH]
    have hend : ∀ (r : BitVec 256) (a1 s1 a2 s2 : List Node),
      compBlocks h (match targetLeaf with
        | none => pure (r, [], [])
        | some tl =>
            if tl / 2 ^ height = 2 * base then pure (r, a1, s1)
            else if tl / 2 ^ height = 2 * base + 1 then pure (r, a2, s2)
            else pure (r, [], [])) = 0 := by
      intro r a1 s1 a2 s2
      cases targetLeaf with
      | none => rfl
      | some tl => dsimp only; split_ifs <;> rfl
    rw [hend, Nat.add_zero]
    have hpow : 2 ^ (height + 1) = 2 ^ height + 2 ^ height := by rw [pow_succ]; omega
    have hpos : 1 ≤ 2 ^ height := Nat.one_le_pow height 2 (by decide)
    rw [hpow, Nat.add_mul]
    omega

theorem compBlocks_keygenIdeal (h : Hash) (sk : SecretKey) :
    compBlocks h (keygenIdeal sk) = KEYGEN_BLOCKS := by
  unfold keygenIdeal
  rw [compBlocks_bind, compBlocks_treehashM h false (skSeedOf sk) 4 0 none none trivial (htHeight 4) 0]
  generalize evalWithAnswerFn h (treehashM false (skSeedOf sk) 4 0 none none (htHeight 4) 0) = res
  rcases res with ⟨root, a, s⟩
  simp only [compBlocks_pure, leafBlocks, htHeight, KEYGEN_BLOCKS]
  norm_num

def wctTreeBlocks (j : Nat) : Nat := if j < 2 then 66047 else 61951

def signWctRemBlocks : Nat → Nat
  | 0 => 0
  | rem + 1 => wctTreeBlocks (WCT_K - (rem + 1)) + signWctRemBlocks rem

theorem signWctRemBlocks_full : signWctRemBlocks WCT_K = 317947 := by decide

theorem compBlocks_signWctLoop (h : Hash) (skSeed : BitVec 128) (pos : Nat)
    (coords : (j : Fin 5) → Fin 512 × Fin (wctM j.val)) :
    ∀ rem roots sigNodes authHi chainHi,
      compBlocks h (signWctLoop skSeed pos coords rem roots sigNodes authHi chainHi) =
        signWctRemBlocks rem := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _; simp [signWctLoop, signWctRemBlocks]
  | succ rem ih =>
    intro roots sigNodes authHi chainHi
    unfold signWctLoop signWctRemBlocks
    dsimp only
    set j := WCT_K - (rem + 1)
    have hsv : validSaveV true j (some (wctUnrankFun j (coords ⟨j, by dsimp only [j]; unfold WCT_K; omega⟩).2)) := by
      intro ci hci
      simp only [treeL, treeMaxStep, ite_true] at hci ⊢
      have hlt := wctUnrankFun_lt j (coords ⟨j, by dsimp only [j]; unfold WCT_K; omega⟩).2 hci
      omega
    rw [compBlocks_bind, compBlocks_treehashM h true skSeed j pos _ _ hsv WCT_HC 0]
    generalize evalWithAnswerFn h (treehashM true skSeed j pos _ _ WCT_HC 0) = res
    rcases res with ⟨rawRootJ, authJ, chainsJ⟩
    rw [ih]
    have htree : 2 ^ WCT_HC * leafBlocks true j + (2 ^ WCT_HC - 1) = wctTreeBlocks j := by
      unfold WCT_HC leafBlocks wctTreeBlocks
      simp only [ite_true]
      split_ifs <;> decide
    rw [htree]

/-! ### Functional Correctness (`signIdeal → verifyIdeal`) -/

theorem evalWithAnswerFn_searchLoop_some {β : Type} (h : Hash)
    (inputs : Nat → Query) (decode : BitVec 256 → Option β) :
    ∀ fuel ctr0 ctr v,
      evalWithAnswerFn h (searchLoop inputs decode fuel ctr0) = some (ctr, v) →
      ctr0 ≤ ctr ∧ ctr < ctr0 + fuel ∧ decode (h (inputs ctr)) = some v := by
  intro fuel
  induction fuel with
  | zero => intro ctr0 ctr v heq; simp [searchLoop] at heq
  | succ fuel ih =>
    intro ctr0 ctr v heq
    unfold searchLoop at heq
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    cases hd : decode (h (inputs ctr0)) with
    | some v0 =>
      rw [hd] at heq
      simp only [evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨le_rfl, by omega, hd⟩
    | none =>
      rw [hd] at heq
      obtain ⟨h1, h2, h3⟩ := ih (ctr0 + 1) ctr v heq
      exact ⟨by omega, by omega, h3⟩

theorem evalWithAnswerFn_authClimbM_append (h : Hash) (isWct : Bool) (layer tree : Nat) :
    ∀ auth1 auth2 lvl nidx curRaw,
      evalWithAnswerFn h (authClimbM isWct layer tree lvl nidx curRaw (auth1 ++ auth2)) =
        evalWithAnswerFn h (authClimbM isWct layer tree (lvl + auth1.length) (nidx / 2 ^ auth1.length)
          (evalWithAnswerFn h (authClimbM isWct layer tree lvl nidx curRaw auth1)) auth2) := by
  intro auth1
  induction auth1 with
  | nil => intro auth2 lvl nidx curRaw; simp [authClimbM]
  | cons sib rest ih =>
    intro auth2 lvl nidx curRaw
    simp only [List.cons_append, authClimbM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, List.length_cons]
    rw [ih auth2 (lvl + 1) (nidx / 2)]
    rw [show lvl + 1 + rest.length = lvl + (rest.length + 1) by omega]
    rw [Nat.div_div_eq_div_mul, show 2 * 2 ^ rest.length = 2 ^ (rest.length + 1) by rw [pow_succ]; ring]

private theorem evalWithAnswerFn_goChains_append (h : Hash) (isWct : Bool) (layer tree leaf maxStep : Nat)
    (vf : Nat → Nat) :
    ∀ cs1 cs2 ci acc,
      evalWithAnswerFn h (verifyTreeM.goChains isWct layer tree leaf vf maxStep ci (cs1 ++ cs2) acc) =
        evalWithAnswerFn h (verifyTreeM.goChains isWct layer tree leaf vf maxStep (ci + cs1.length) cs2
          ((evalWithAnswerFn h (verifyTreeM.goChains isWct layer tree leaf vf maxStep ci cs1 acc)).reverse)) := by
  intro cs1
  induction cs1 with
  | nil => intro cs2 ci acc; simp [verifyTreeM.goChains]
  | cons nd rest ih =>
    intro cs2 ci acc
    simp only [List.cons_append, verifyTreeM.goChains, evalWithAnswerFn_bind, List.length_cons]
    rw [ih cs2 (ci + 1), show ci + 1 + rest.length = ci + (rest.length + 1) by omega]

theorem treeMaxStep_odd (isWct : Bool) (layer : Nat) : treeMaxStep isWct layer % 2 = 1 := by
  unfold treeMaxStep wctWc
  cases isWct
  · simp [HT_W]
  · simp only [ite_true]; split_ifs <;> decide

set_option maxRecDepth 2000 in
theorem evalWithAnswerFn_leafM_spec (h : Hash) (isWct : Bool) (skSeed : BitVec 128)
    (layer tree leaf : Nat) (saveV : Option (Nat → Nat)) (hsv : validSaveV isWct layer saveV) :
    let res := evalWithAnswerFn h (leafM isWct skSeed layer tree leaf saveV)
    res.1 = (evalWithAnswerFn h (leafM isWct skSeed layer tree leaf none)).1 ∧
    (∀ vf, saveV = some vf →
      res.2.length = treeL isWct layer ∧
      (∀ ci (hci : ci < res.2.length), vf ci % 2 = 1 → nodeHi res.2[ci] = false) ∧
      evalWithAnswerFn h (verifyTreeM isWct layer tree leaf 0 vf res.2 []) = res.1) := by
  set L := treeL isWct layer
  set maxStep := treeMaxStep isWct layer
  have hmaxOdd : maxStep % 2 = 1 := treeMaxStep_odd isWct layer
  have hsplit : ∀ (vf : Nat → Nat) ci s, ci < L → vf ci ≤ maxStep →
      let mid := evalWithAnswerFn h (chainM isWct layer tree leaf ci 0 (maxStep - vf ci) s)
      let e := evalWithAnswerFn h (chainM isWct layer tree leaf ci (maxStep - vf ci) (vf ci) mid)
      e = evalWithAnswerFn h (chainM isWct layer tree leaf ci 0 maxStep s) := by
    intro vf ci s _ hvle
    have hadd := congrArg (evalWithAnswerFn h) (chainM_add isWct layer tree leaf ci (maxStep - vf ci) (vf ci) 0 s)
    rw [evalWithAnswerFn_bind, Nat.zero_add, show maxStep - vf ci + vf ci = maxStep by omega] at hadd
    exact hadd
  have hgo : ∀ rem pair ends endsN saved,
      ends = endsN →
      2 * pair ≤ L → L ≤ 2 * (pair + rem) → 2 * (pair + rem) ≤ L + 1 →
      (∀ vf, saveV = some vf →
        saved.length = 2 * pair ∧
        (∀ ci (hci : ci < saved.reverse.length), vf ci % 2 = 1 → nodeHi saved.reverse[ci] = false) ∧
        evalWithAnswerFn h (verifyTreeM.goChains isWct layer tree leaf vf maxStep 0 saved.reverse []) = ends.reverse) →
      let r1 := evalWithAnswerFn h (leafM.goPairs isWct skSeed layer tree leaf saveV L maxStep pair rem ends saved)
      let r0 := evalWithAnswerFn h (leafM.goPairs isWct skSeed layer tree leaf none L maxStep pair rem endsN [])
      r1.1 = r0.1 ∧
      (∀ vf, saveV = some vf →
        r1.2.length = L ∧
        (∀ ci (hci : ci < r1.2.length), vf ci % 2 = 1 → nodeHi r1.2[ci] = false) ∧
        evalWithAnswerFn h (verifyTreeM.goChains isWct layer tree leaf vf maxStep 0 r1.2 []) = r1.1) := by
    intro rem
    induction rem with
    | zero =>
      intro pair ends endsN saved heq h1 h2 _ hinv
      simp only [leafM.goPairs, evalWithAnswerFn_pure, heq, true_and]
      intro vf hvf
      obtain ⟨hlen, hhi, hch⟩ := hinv vf hvf
      have hp : 2 * pair = L := by omega
      exact ⟨by simp [hlen, hp], hhi, by rw [hch, heq]⟩
    | succ rem ih =>
      intro pair ends endsN saved heq h1 h2 h3 hinv
      dsimp only
      rw [leafM.goPairs, leafM.goPairs]
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      let ans := h (wirePrf isWct layer tree leaf pair skSeed)
      let s0 := seedNode (ans.extractLsb' 0 128)
      let s1 := seedNode (ans.extractLsb' 128 128)
      cases saveV with
      | none =>
        simp only [chainWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        by_cases hci1 : 2 * pair + 1 < L
        · simp only [hci1, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
          exact ih (pair + 1) _ _ _ (by simp [heq]) (by omega) (by omega) (by omega) (fun _ hc => by cases hc)
        · simp only [hci1, ↓reduceIte]
          have hrem0 : rem = 0 := by omega
          subst hrem0
          simp [leafM.goPairs, heq]
      | some vf =>
        simp only [chainWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        have hv0le : vf (2 * pair) ≤ maxStep := hsv (2 * pair) (by omega)
        have he0 : evalWithAnswerFn h (chainM isWct layer tree leaf (2 * pair) (maxStep - vf (2 * pair)) (vf (2 * pair))
            (evalWithAnswerFn h (chainM isWct layer tree leaf (2 * pair) 0 (maxStep - vf (2 * pair)) s0))) =
            evalWithAnswerFn h (chainM isWct layer tree leaf (2 * pair) 0 maxStep s0) :=
          hsplit vf (2 * pair) s0 (by omega) hv0le
        let mid0 := evalWithAnswerFn h (chainM isWct layer tree leaf (2 * pair) 0 (maxStep - vf (2 * pair)) s0)
        let e0 := evalWithAnswerFn h (chainM isWct layer tree leaf (2 * pair) (maxStep - vf (2 * pair)) (vf (2 * pair)) mid0)
        obtain ⟨hlen, hhi, hch⟩ := hinv vf rfl
        have hmid0Hi : vf (2 * pair) % 2 = 1 → nodeHi mid0 = false := by
          intro hodd
          apply nodeHi_eval_chainM_even h isWct layer tree leaf (2 * pair) (maxStep - vf (2 * pair)) 0 s0
          · intro _; exact nodeHi_seedNode _
          · omega
        have hhi1 : ∀ ci (hci : ci < (mid0 :: saved).reverse.length), vf ci % 2 = 1 →
            nodeHi (mid0 :: saved).reverse[ci] = false := by
          intro ci hci hodd
          simp only [List.reverse_cons] at hci ⊢
          by_cases hlt : ci < saved.reverse.length
          · rw [List.getElem_append_left hlt]; exact hhi ci hlt hodd
          · have hciEq : ci = 2 * pair := by simp [hlen] at hlt hci; omega
            rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
            have hidx0 : ci - saved.reverse.length = 0 := by simp [hlen]; omega
            simp only [hidx0, List.getElem_cons_zero]
            exact hmid0Hi (hciEq ▸ hodd)
        have hch1 : evalWithAnswerFn h (verifyTreeM.goChains isWct layer tree leaf vf maxStep 0 (mid0 :: saved).reverse []) =
            (e0 :: ends).reverse := by
          rw [List.reverse_cons, evalWithAnswerFn_goChains_append, hch, List.length_reverse, hlen]
          simp only [Nat.zero_add, verifyTreeM.goChains, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
            List.reverse_cons, List.reverse_reverse, e0, mid0]
        by_cases hci1 : 2 * pair + 1 < L
        · simp only [hci1, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
          have hv1le : vf (2 * pair + 1) ≤ maxStep := hsv (2 * pair + 1) hci1
          have he1 : evalWithAnswerFn h (chainM isWct layer tree leaf (2 * pair + 1) (maxStep - vf (2 * pair + 1)) (vf (2 * pair + 1))
              (evalWithAnswerFn h (chainM isWct layer tree leaf (2 * pair + 1) 0 (maxStep - vf (2 * pair + 1)) s1))) =
              evalWithAnswerFn h (chainM isWct layer tree leaf (2 * pair + 1) 0 maxStep s1) :=
            hsplit vf (2 * pair + 1) s1 hci1 hv1le
          let mid1 := evalWithAnswerFn h (chainM isWct layer tree leaf (2 * pair + 1) 0 (maxStep - vf (2 * pair + 1)) s1)
          let e1 := evalWithAnswerFn h (chainM isWct layer tree leaf (2 * pair + 1) (maxStep - vf (2 * pair + 1)) (vf (2 * pair + 1)) mid1)
          have hmid1Hi : vf (2 * pair + 1) % 2 = 1 → nodeHi mid1 = false := by
            intro hodd
            apply nodeHi_eval_chainM_even h isWct layer tree leaf (2 * pair + 1) (maxStep - vf (2 * pair + 1)) 0 s1
            · intro _; exact nodeHi_seedNode _
            · omega
          have hhi2 : ∀ ci (hci : ci < (mid1 :: mid0 :: saved).reverse.length), vf ci % 2 = 1 →
              nodeHi (mid1 :: mid0 :: saved).reverse[ci] = false := by
            intro ci hci hodd
            have hrev : (mid1 :: mid0 :: saved).reverse = (mid0 :: saved).reverse ++ [mid1] := List.reverse_cons
            simp only [hrev] at hci ⊢
            by_cases hlt : ci < (mid0 :: saved).reverse.length
            · rw [List.getElem_append_left hlt]; exact hhi1 ci hlt hodd
            · have hciEq : ci = 2 * pair + 1 := by simp [hlen] at hlt hci; omega
              rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
              have hidx0 : ci - (mid0 :: saved).reverse.length = 0 := by simp [hlen]; omega
              simp only [hidx0, List.getElem_cons_zero]
              exact hmid1Hi (hciEq ▸ hodd)
          have hch2 : evalWithAnswerFn h (verifyTreeM.goChains isWct layer tree leaf vf maxStep 0 (mid1 :: mid0 :: saved).reverse []) =
              (e1 :: e0 :: ends).reverse := by
            rw [List.reverse_cons, evalWithAnswerFn_goChains_append, hch1, List.length_reverse, List.length_cons, hlen]
            simp only [Nat.zero_add, verifyTreeM.goChains, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
              List.reverse_cons, List.reverse_reverse, e1, mid1]
          exact ih (pair + 1) _ _ _ (by simp only [heq, List.cons.injEq]; exact ⟨he1, he0, trivial⟩) (by omega) (by omega) (by omega) (fun vf' hvf' => by
            injection hvf' with hEq; subst hEq
            exact ⟨by simp [hlen]; omega, hhi2, hch2⟩)
        · simp only [hci1, ↓reduceIte]
          have hrem0 : rem = 0 := by omega
          subst hrem0
          have hL : 2 * pair + 1 = L := by omega
          simp only [leafM.goPairs, evalWithAnswerFn_pure]
          refine ⟨by simp only [heq, List.reverse_inj, List.cons.injEq]; exact ⟨he0, trivial⟩, fun vf' hvf' => ?_⟩
          injection hvf' with hEq; subst hEq
          exact ⟨by simp [hlen, hL], hhi1, hch1⟩
  have hres := hgo ((L + 1) / 2) 0 [] [] [] rfl (by omega) (by omega) (by omega)
    (fun vf _ => ⟨rfl, (fun _ hci => by cases hci), by simp [verifyTreeM.goChains]⟩)
  unfold leafM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  constructor
  · rw [hres.1]
  · intro vf hvf
    obtain ⟨hlen, hhi, hch⟩ := hres.2 vf hvf
    refine ⟨hlen, hhi, ?_⟩
    unfold verifyTreeM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, authClimbM, evalWithAnswerFn_pure]
    rw [hch]

theorem evalWithAnswerFn_treehashM_spec (h : Hash) (isWct : Bool) (skSeed : BitVec 128)
    (layer tree : Nat) (targetLeaf : Option Nat) (saveV : Option (Nat → Nat))
    (hsv : validSaveV isWct layer saveV) :
    ∀ height base,
      let res := evalWithAnswerFn h (treehashM isWct skSeed layer tree targetLeaf saveV height base)
      res.1 = (evalWithAnswerFn h (treehashM isWct skSeed layer tree none none height base)).1 ∧
      (∀ tl vf, targetLeaf = some tl → saveV = some vf → tl / 2 ^ height = base →
        res.2.2.length = treeL isWct layer ∧
        res.2.1.length = height ∧
        (∀ ci (hci : ci < res.2.2.length), vf ci % 2 = 1 → nodeHi res.2.2[ci] = false) ∧
        (∀ lvl (hlvl : lvl < res.2.1.length), lvl % 2 = 0 → nodeHi res.2.1[lvl] = false) ∧
        evalWithAnswerFn h (verifyTreeM isWct layer tree tl height vf res.2.2 res.2.1) = res.1) := by
  intro height
  induction height with
  | zero =>
    intro base
    let sv0 : Option (Nat → Nat) := match targetLeaf with | some tl => if tl = base then saveV else none | none => none
    have h1 : evalWithAnswerFn h (treehashM isWct skSeed layer tree targetLeaf saveV 0 base) =
        let r := evalWithAnswerFn h (leafM isWct skSeed layer tree base sv0)
        (r.1, [], r.2) := by
      simp only [treehashM, evalWithAnswerFn_bind, evalWithAnswerFn_pure, sv0]
    have h0 : evalWithAnswerFn h (treehashM isWct skSeed layer tree none none 0 base) =
        let r := evalWithAnswerFn h (leafM isWct skSeed layer tree base none)
        (r.1, [], r.2) := by
      simp only [treehashM, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have hsv' : validSaveV isWct layer sv0 := by
      dsimp only [sv0]
      cases targetLeaf with
      | none => trivial
      | some tl =>
        by_cases heq : tl = base
        · simp only [heq, ↓reduceIte]; exact hsv
        · simp only [heq, ↓reduceIte]; trivial
    have hlf := evalWithAnswerFn_leafM_spec h isWct skSeed layer tree base sv0 hsv'
    refine ⟨by rw [h1, h0]; exact hlf.1, fun tl vf htl hvf hdiv => ?_⟩
    subst htl hvf
    simp only [pow_zero, Nat.div_one] at hdiv
    subst hdiv
    rw [h1]
    dsimp only [sv0] at hlf ⊢
    simp only [↓reduceIte] at hlf ⊢
    obtain ⟨hlen, hhiCh, hv⟩ := hlf.2 vf rfl
    exact ⟨hlen, rfl, hhiCh, (fun _ hlvl => by cases hlvl), hv⟩
  | succ height ih =>
    intro base
    have ihL := ih (2 * base)
    have ihR := ih (2 * base + 1)
    let resL := evalWithAnswerFn h (treehashM isWct skSeed layer tree targetLeaf saveV height (2 * base))
    let resR := evalWithAnswerFn h (treehashM isWct skSeed layer tree targetLeaf saveV height (2 * base + 1))
    let left := ansNodeParity (height % 2 == 1) resL.1
    let right := ansNodeParity (height % 2 == 1) resR.1
    let root := h (wireH isWct layer tree base (height + 1) left right)
    have h1 : evalWithAnswerFn h (treehashM isWct skSeed layer tree targetLeaf saveV (height + 1) base) =
        match targetLeaf with
        | none => (root, [], [])
        | some tl =>
            if tl / 2 ^ height = 2 * base then (root, resL.2.1 ++ [right], resL.2.2)
            else if tl / 2 ^ height = 2 * base + 1 then (root, resR.2.1 ++ [left], resR.2.2)
            else (root, [], []) := by
      rw [treehashM]; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      cases targetLeaf with
      | none => simp only [evalWithAnswerFn_pure, root, left, right, resL, resR]
      | some tl => dsimp only; split_ifs <;> simp only [evalWithAnswerFn_pure, root, left, right, resL, resR]
    have h0 : (evalWithAnswerFn h (treehashM isWct skSeed layer tree none none (height + 1) base)).1 =
        h (wireH isWct layer tree base (height + 1)
          (ansNodeParity (height % 2 == 1) (evalWithAnswerFn h (treehashM isWct skSeed layer tree none none height (2 * base))).1)
          (ansNodeParity (height % 2 == 1) (evalWithAnswerFn h (treehashM isWct skSeed layer tree none none height (2 * base + 1))).1)) := by
      rw [treehashM]; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
    refine ⟨?_, fun tl vf htl hvf hdiv => ?_⟩
    · rw [h1, h0]
      cases targetLeaf with
      | none => simp only [root, left, right, resL, resR]; rw [ihL.1, ihR.1]
      | some tl => dsimp only; split_ifs <;> (simp only [root, left, right, resL, resR]; rw [ihL.1, ihR.1])
    · subst htl hvf
      have hcases : tl / 2 ^ height = 2 * base ∨ tl / 2 ^ height = 2 * base + 1 := by
        have h2 : (tl / 2 ^ height) / 2 = base := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hdiv
        omega
      rcases hcases with hL | hR
      · have h1L : evalWithAnswerFn h (treehashM isWct skSeed layer tree (some tl) (some vf) (height + 1) base) =
            (root, resL.2.1 ++ [right], resL.2.2) := by
          rw [h1]; simp only [hL, ↓reduceIte]
        rw [h1L]
        dsimp only [resL]
        obtain ⟨hsvL, hlenL, hhiChL, hhiAuthL, hverL⟩ := ihL.2 tl vf rfl rfl hL
        refine ⟨hsvL, by simp [hlenL], hhiChL, ?_, ?_⟩
        · intro lvl hlvl hev
          by_cases hlt : lvl < (evalWithAnswerFn h (treehashM isWct skSeed layer tree (some tl) (some vf) height (2 * base))).2.1.length
          · rw [List.getElem_append_left hlt]; exact hhiAuthL lvl hlt hev
          · have hEq : lvl = height := by simp [hlenL] at hlt hlvl; omega
            rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
            have hidx0 : lvl - (evalWithAnswerFn h (treehashM isWct skSeed layer tree (some tl) (some vf) height (2 * base))).2.1.length = 0 := by omega
            simp only [hidx0, List.getElem_cons_zero, right]
            have hb : (height % 2 == 1) = false := by simp [hEq ▸ hev]
            rw [hb]; exact nodeHi_ansNodeParity_false _
        · unfold verifyTreeM at hverL ⊢
          simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hverL ⊢
          rw [evalWithAnswerFn_authClimbM_append, hverL, hlenL, Nat.zero_add, hL]
          simp only [authClimbM, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
            evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, root, left, right, resL]
      · have hne : ¬ (2 * base + 1 = 2 * base) := by omega
        have h1R : evalWithAnswerFn h (treehashM isWct skSeed layer tree (some tl) (some vf) (height + 1) base) =
            (root, resR.2.1 ++ [left], resR.2.2) := by
          rw [h1]; simp only [hR, hne, ↓reduceIte]
        rw [h1R]
        dsimp only [resR]
        obtain ⟨hsvR, hlenR, hhiChR, hhiAuthR, hverR⟩ := ihR.2 tl vf rfl rfl hR
        refine ⟨hsvR, by simp [hlenR], hhiChR, ?_, ?_⟩
        · intro lvl hlvl hev
          by_cases hlt : lvl < (evalWithAnswerFn h (treehashM isWct skSeed layer tree (some tl) (some vf) height (2 * base + 1))).2.1.length
          · rw [List.getElem_append_left hlt]; exact hhiAuthR lvl hlt hev
          · have hEq : lvl = height := by simp [hlenR] at hlt hlvl; omega
            rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
            have hidx0 : lvl - (evalWithAnswerFn h (treehashM isWct skSeed layer tree (some tl) (some vf) height (2 * base + 1))).2.1.length = 0 := by omega
            simp only [hidx0, List.getElem_cons_zero, left]
            have hb : (height % 2 == 1) = false := by simp [hEq ▸ hev]
            rw [hb]; exact nodeHi_ansNodeParity_false _
        · unfold verifyTreeM at hverR ⊢
          simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hverR ⊢
          rw [evalWithAnswerFn_authClimbM_append, hverR, hlenR, Nat.zero_add, hR]
          have hmod : (2 * base + 1) % 2 ≠ 0 := by omega
          have hdv : (2 * base + 1) / 2 = base := by omega
          simp only [authClimbM, hmod, ↓reduceIte, hdv,
            evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, root, left, right, resR]

private theorem unpackChains_eq (nodeLoFn : Fin TOTAL_NODES → BitVec 128) (hiBits : BitVec HI_BITS)
    (sigBase hiBase len : Nat) (vf : Nat → Nat) (sub : List Node)
    (hlen : sub.length = len) (hbound : sigBase + len ≤ TOTAL_NODES)
    (hlo : ∀ i (hi : i < len), nodeLoFn ⟨sigBase + i, by omega⟩ = nodeLo (sub.getD i 0))
    (hhiEven : ∀ i (_hi : i < len), vf i % 2 = 0 →
      hiBits.getLsbD (hiBase + oddPrefix vf i) = nodeHi (sub.getD i 0))
    (hhiOdd : ∀ i (hi : i < sub.length), vf i % 2 = 1 → nodeHi sub[i] = false) :
    unpackChains nodeLoFn hiBits sigBase hiBase len vf = sub := by
  apply List.ext_getElem
  · simp [unpackChains, hlen]
  · intro i hi1 hi2
    have hi : i < len := by simp [unpackChains] at hi1; exact hi1
    rw [unpackChains_getElem nodeLoFn hiBits sigBase hiBase len vf hi (by omega)]
    apply node_ext
    · rw [nodeLo_mkNode, hlo i hi]
      simp [List.getD_eq_getElem?_getD, hi2]
    · rw [nodeHi_mkNode]
      by_cases hev : vf i % 2 = 0
      · simp only [hev, ↓reduceIte, hhiEven i hi hev, List.getD_eq_getElem?_getD, hi2,
          List.getElem?_eq_getElem, Option.getD_some]
      · have hodd : vf i % 2 = 1 := by omega
        simp only [hev, ↓reduceIte]
        exact (hhiOdd i hi2 hodd).symm

private theorem unpackAuth_eq (nodeLoFn : Fin TOTAL_NODES → BitVec 128) (hiBits : BitVec HI_BITS)
    (sigBase authHiBase height : Nat) (sub : List Node)
    (hlen : sub.length = height) (hbound : sigBase + height ≤ TOTAL_NODES)
    (hlo : ∀ i (hi : i < height), nodeLoFn ⟨sigBase + i, by omega⟩ = nodeLo (sub.getD i 0))
    (hhiOdd : ∀ i (_hi : i < height), i % 2 = 1 →
      hiBits.getLsbD (authHiBase + i / 2) = nodeHi (sub.getD i 0))
    (hhiEven : ∀ i (hi : i < sub.length), i % 2 = 0 → nodeHi sub[i] = false) :
    unpackAuth nodeLoFn hiBits sigBase authHiBase height = sub := by
  apply List.ext_getElem
  · simp [unpackAuth, hlen]
  · intro i hi1 hi2
    have hi : i < height := by simp [unpackAuth] at hi1; exact hi1
    rw [unpackAuth_getElem nodeLoFn hiBits sigBase authHiBase height hi (by omega)]
    apply node_ext
    · rw [nodeLo_mkNode, hlo i hi]
      simp [List.getD_eq_getElem?_getD, hi2]
    · rw [nodeHi_mkNode]
      by_cases hodd : i % 2 = 1
      · simp only [hodd, ↓reduceIte, hhiOdd i hi hodd, List.getD_eq_getElem?_getD, hi2,
          List.getElem?_eq_getElem, Option.getD_some]
      · have hev : i % 2 = 0 := by omega
        simp only [hodd, ↓reduceIte]
        exact (hhiEven i hi2 hev).symm

private theorem wctSigBase_step (j : Nat) (hj : j < WCT_K) :
    wctSigBase j + wctLc j + WCT_HC = wctSigBase (j + 1) := by
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by unfold WCT_K at hj; omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem wctChainHiBase_step (j : Nat) (hj : j < WCT_K) :
    wctChainHiBase j + wctHiCap j = wctChainHiBase (j + 1) := by
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by unfold WCT_K at hj; omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem htSigBase_step (l : Nat) (hl : l < D_LAYERS) :
    htSigBase l + HT_L + htHeight l = htSigBase (l + 1) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem htChainHiBase_step (l : Nat) (hl : l < D_LAYERS) :
    htChainHiBase l + htHiCap l = htChainHiBase (l + 1) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem wctChainHiBase_ge (j : Nat) (hj : j < WCT_K) : 40 ≤ wctChainHiBase j := by
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by unfold WCT_K at hj; omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem wctChainHiBase_add_le (j : Nat) (hj : j < WCT_K) : wctChainHiBase j + wctHiCap j ≤ 58 := by
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by unfold WCT_K at hj; omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem wctSigBase_add_le (j : Nat) (hj : j < WCT_K) : wctSigBase j + wctLc j + WCT_HC ≤ 68 := by
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by unfold WCT_K at hj; omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem htChainHiBase_ge (l : Nat) (hl : l < D_LAYERS) : 58 ≤ htChainHiBase l := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem htChainHiBase_add_le (l : Nat) (hl : l < D_LAYERS) : htChainHiBase l + htHiCap l ≤ 116 := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem htSigBase_add_le (l : Nat) (hl : l < D_LAYERS) : htSigBase l + HT_L + htHeight l ≤ TOTAL_NODES := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide

private def remPosBound : Nat → Nat
  | 0 => 1
  | 1 => 2 ^ 8
  | 2 => 2 ^ 16
  | 3 => 2 ^ 25
  | 4 => 2 ^ 34
  | _ => 2 ^ 43

theorem honest_correct (h : Hash) (sk : SecretKey) (msg : Message)
    (pk : PublicKey) (sig : Bytes S_BYTES)
    (hkg : evalWithAnswerFn h (keygenIdeal sk) = some pk)
    (hsg : evalWithAnswerFn h (signIdeal (sk, msg)) = some sig) :
    evalWithAnswerFn h (verifyIdeal (msg, pk, sig)) = some () := by
  unfold keygenIdeal at hkg
  rw [evalWithAnswerFn_bind] at hkg
  generalize hkg_th : evalWithAnswerFn h (treehashM false (skSeedOf sk) 4 0 none none (htHeight 4) 0) = kgRes at hkg
  rcases kgRes with ⟨topRaw, kgAuth, kgSv⟩
  simp only [evalWithAnswerFn_pure, Option.some.injEq] at hkg
  unfold signIdeal at hsg
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hsg
  set r := (h (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128
  cases hf : evalWithAnswerFn h (searchLoop (fun c => wireHMsg c r msg) decodeHMsg M_FTS 0) with
  | none => rw [hf] at hsg; simp at hsg
  | some pFts =>
    rw [hf] at hsg
    rcases pFts with ⟨ctrFts, posBv, coords⟩
    obtain ⟨_, hctrFtsLt, hdecHMsg⟩ := evalWithAnswerFn_searchLoop_some h _ _ M_FTS 0 ctrFts (posBv, coords) hf
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hsg
    generalize hwctEq : evalWithAnswerFn h (signWctLoop (skSeedOf sk) posBv.toNat coords WCT_K [] [] [] []) = wctRes at hsg
    rcases wctRes with ⟨treeRoots, wctSigNodes, wctAuthHi, wctChainHi⟩
    dsimp only at hsg
    set frAns := h (wireForestRoot posBv.toNat treeRoots)
    cases hht : evalWithAnswerFn h (signHtLoop (skSeedOf sk) D_LAYERS posBv.toNat frAns wctSigNodes [] [] []) with
    | none => rw [hht] at hsg; simp at hsg
    | some htRes =>
      rw [hht] at hsg
      rcases htRes with ⟨allNodes, htAuthHi, htChainHi, ctrsHt⟩
      simp only [evalWithAnswerFn_pure, Option.some.injEq] at hsg
      set allHi := wctAuthHi ++ htAuthHi ++ wctChainHi ++ htChainHi
      set pSig : ParsedSig := {
        r      := r
        nodeLo := fun k => nodeLo (allNodes.getD k.val 0)
        hiBits := bitVecOfFn HI_BITS (fun i => allHi.getD i false)
        ctrsHt := fun l => ctrsHt.getD l.val 0
        ctrFts := BitVec.ofNat 25 ctrFts
      }
      -- Analyze WCT loop
      have hwctInv : ∀ rem roots accNodes accAuthHi accChainHi,
          rem ≤ WCT_K →
          accNodes.length = wctSigBase (WCT_K - rem) →
          accAuthHi.length = 4 * (WCT_K - rem) →
          accChainHi.length = wctChainHiBase (WCT_K - rem) - 40 →
          let res := evalWithAnswerFn h (signWctLoop (skSeedOf sk) posBv.toNat coords rem roots accNodes accAuthHi accChainHi)
          res.2.1.length = 68 ∧
          res.2.2.1.length = 20 ∧
          res.2.2.2.length = 18 ∧
          (∀ i < accNodes.length, res.2.1.getD i 0 = accNodes.getD i 0) ∧
          (∀ i < accAuthHi.length, res.2.2.1.getD i false = accAuthHi.getD i false) ∧
          (∀ i < accChainHi.length, res.2.2.2.getD i false = accChainHi.getD i false) ∧
          (∀ (nodeLoFn : Fin TOTAL_NODES → BitVec 128) (hiBits : BitVec HI_BITS),
            (∀ k : Fin TOTAL_NODES, k.val < 68 → nodeLoFn k = nodeLo (res.2.1.getD k.val 0)) →
            (∀ i, i < 20 → hiBits.getLsbD i = res.2.2.1.getD i false) →
            (∀ i, i < 18 → hiBits.getLsbD (40 + i) = res.2.2.2.getD i false) →
            evalWithAnswerFn h (verifyWctLoop posBv.toNat coords nodeLoFn hiBits rem roots) = some res.1) := by
        intro rem
        induction rem with
        | zero =>
          intro roots accNodes accAuthHi accChainHi _ hlenN hlenA hlenC
          dsimp only
          rw [signWctLoop]
          simp only [evalWithAnswerFn_pure, WCT_K, Nat.sub_zero, wctSigBase, wctChainHiBase] at hlenN hlenA hlenC ⊢
          refine ⟨hlenN, hlenA, hlenC, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ _ _ _ => ?_⟩
          rw [verifyWctLoop, evalWithAnswerFn_pure]
        | succ rem ih =>
          intro roots accNodes accAuthHi accChainHi hrem hlenN hlenA hlenC
          dsimp only
          rw [signWctLoop, evalWithAnswerFn_bind]
          set j := WCT_K - (rem + 1)
          have hjLt : j < WCT_K := by dsimp only [j]; unfold WCT_K at hrem ⊢; omega
          have hjSucc : j + 1 = WCT_K - rem := by dsimp only [j]; unfold WCT_K at hrem ⊢; omega
          set cr := coords ⟨j, by dsimp only [j]; unfold WCT_K; omega⟩
          set vf := wctUnrankFun j cr.2
          have hsv : validSaveV true j (some vf) := by
            intro ci hci; simp only [treeL, treeMaxStep, ite_true] at hci ⊢
            have hlt := wctUnrankFun_lt j cr.2 hci
            dsimp only [vf]
            omega
          have hdiv : cr.1.val / 2 ^ WCT_HC = 0 := Nat.div_eq_of_lt (by simp [WCT_HC])
          have hthSpec := (evalWithAnswerFn_treehashM_spec h true (skSeedOf sk) j posBv.toNat (some cr.1.val) (some vf) hsv WCT_HC 0).2
            cr.1.val vf rfl rfl hdiv
          generalize hthEq : evalWithAnswerFn h (treehashM true (skSeedOf sk) j posBv.toNat (some cr.1.val) (some vf) WCT_HC 0) = th
          rw [hthEq] at hthSpec
          rcases th with ⟨rawRootJ, authJ, chainsJ⟩
          obtain ⟨hlenCh, hlenAuth, hhiCh, hhiAuth, hverTree⟩ := hthSpec
          dsimp only at hlenCh hlenAuth hhiCh hhiAuth hverTree ⊢
          simp only [treeL, ite_true] at hlenCh
          have hoddLe : oddPrefix vf chainsJ.length ≤ wctHiCap j := by
            rw [hlenCh]; exact wctUnrankFun_odd_le j cr.2
          have hnextLenN : (accNodes ++ chainsJ ++ authJ).length = wctSigBase (WCT_K - rem) := by
            rw [← hjSucc, ← wctSigBase_step j hjLt]
            simp [List.length_append, hlenN, hlenCh, hlenAuth]; omega
          have hnextLenA : (accAuthHi ++ packAuthHi authJ).length = 4 * (WCT_K - rem) := by
            simp only [List.length_append, hlenA, packAuthHi_length]
            rw [← hjSucc]; omega
          have hcbGe : 40 ≤ wctChainHiBase j := wctChainHiBase_ge j hjLt
          have hnextLenC : (accChainHi ++ packChainHi vf chainsJ (wctHiCap j)).length = wctChainHiBase (WCT_K - rem) - 40 := by
            rw [List.length_append, hlenC, packChainHi_length vf chainsJ (wctHiCap j) hoddLe,
                ← hjSucc, ← wctChainHiBase_step j hjLt]
            omega
          obtain ⟨hfinN, hfinA, hfinC, hpresN, hpresA, hpresC, hihVer⟩ :=
            ih (ansNode rawRootJ :: roots) (accNodes ++ chainsJ ++ authJ)
              (accAuthHi ++ packAuthHi authJ) (accChainHi ++ packChainHi vf chainsJ (wctHiCap j))
              (by omega) hnextLenN hnextLenA hnextLenC
          refine ⟨hfinN, hfinA, hfinC, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun nodeLoFn hiBits hlo hA hC => ?_⟩
          · rw [hpresN i (by simp [List.length_append]; omega), List.append_assoc, getD_append_left _ _ i 0 hi]
          · rw [hpresA i (by simp [List.length_append]; omega), getD_append_left _ _ i false hi]
          · rw [hpresC i (by simp [List.length_append]; omega), getD_append_left _ _ i false hi]
          · rw [verifyWctLoop]
            dsimp only
            have hcbLe : wctChainHiBase j + wctHiCap j ≤ 58 := wctChainHiBase_add_le j hjLt
            have hsigLe : wctSigBase j + wctLc j + WCT_HC ≤ 68 := wctSigBase_add_le j hjLt
            have hchk : checkHiZero hiBits (wctChainHiBase j) (oddPrefix vf (wctLc j)) (wctHiCap j) = true := by
              rw [checkHiZero_iff]
              intro k hk1 hk2
              have hidx : wctChainHiBase j - 40 + k < 18 := by omega
              have hadd : 40 + (wctChainHiBase j - 40 + k) = wctChainHiBase j + k := by omega
              rw [← hadd, hC _ hidx]
              have hltNew : wctChainHiBase j - 40 + k < (accChainHi ++ packChainHi vf chainsJ (wctHiCap j)).length := by
                rw [List.length_append, hlenC, packChainHi_length _ _ _ hoddLe]; omega
              rw [hpresC _ hltNew, getD_append_right accChainHi _ _ false (by omega), hlenC,
                  show wctChainHiBase j - 40 + k - (wctChainHiBase j - 40) = k by omega]
              exact packChainHi_getD_unused vf chainsJ (wctHiCap j) (by rw [hlenCh]; exact hk1) hk2
            rw [if_pos hchk, evalWithAnswerFn_bind]
            have hchEq : unpackChains nodeLoFn hiBits (wctSigBase j) (wctChainHiBase j) (wctLc j) vf = chainsJ := by
              apply unpackChains_eq nodeLoFn hiBits (wctSigBase j) (wctChainHiBase j) (wctLc j) vf chainsJ
                hlenCh (by simp [TOTAL_NODES]; omega)
              · intro i hi
                rw [hlo ⟨wctSigBase j + i, by simp [TOTAL_NODES]; omega⟩ (by dsimp only; omega)]
                have hltNew : wctSigBase j + i < (accNodes ++ chainsJ ++ authJ).length := by
                  simp only [List.length_append, hlenN, hlenCh, hlenAuth]; omega
                rw [hpresN _ hltNew, getD_append_left (accNodes ++ chainsJ) authJ _ 0 (by simp [List.length_append, hlenN, hlenCh]; omega)]
                rw [getD_append_right accNodes chainsJ _ 0 (by omega), hlenN, show wctSigBase j + i - wctSigBase j = i by omega]
              · intro i hi hev
                have hopLt : oddPrefix vf i < wctHiCap j :=
                  lt_of_lt_of_le (oddPrefix_lt_of_even vf hi hev) (by rw [← hlenCh]; exact hoddLe)
                have hidx : wctChainHiBase j - 40 + oddPrefix vf i < 18 := by omega
                have hadd : 40 + (wctChainHiBase j - 40 + oddPrefix vf i) = wctChainHiBase j + oddPrefix vf i := by omega
                rw [← hadd, hC _ hidx]
                have hltNew : wctChainHiBase j - 40 + oddPrefix vf i < (accChainHi ++ packChainHi vf chainsJ (wctHiCap j)).length := by
                  rw [List.length_append, hlenC, packChainHi_length _ _ _ hoddLe]; omega
                rw [hpresC _ hltNew, getD_append_right accChainHi _ _ false (by omega), hlenC,
                    show wctChainHiBase j - 40 + oddPrefix vf i - (wctChainHiBase j - 40) = oddPrefix vf i by omega]
                exact packChainHi_getD_even vf chainsJ (wctHiCap j) (by rw [hlenCh]; exact hi) hev
              · exact hhiCh
            have hauthEq : unpackAuth nodeLoFn hiBits (wctSigBase j + wctLc j) (wctAuthHiBase j) WCT_HC = authJ := by
              apply unpackAuth_eq nodeLoFn hiBits (wctSigBase j + wctLc j) (wctAuthHiBase j) WCT_HC authJ
                hlenAuth (by simp [TOTAL_NODES]; omega)
              · intro i hi
                rw [hlo ⟨wctSigBase j + wctLc j + i, by simp [TOTAL_NODES]; omega⟩ (by dsimp only; omega)]
                have hltNew : wctSigBase j + wctLc j + i < (accNodes ++ chainsJ ++ authJ).length := by
                  simp only [List.length_append, hlenN, hlenCh, hlenAuth]; omega
                rw [hpresN _ hltNew, getD_append_right (accNodes ++ chainsJ) authJ _ 0 (by simp [List.length_append, hlenN, hlenCh])]
                simp only [List.length_append, hlenN, hlenCh, show wctSigBase j + wctLc j + i - (wctSigBase j + wctLc j) = i by omega]
              · intro i hi hodd
                have ht : i / 2 < 4 := by unfold WCT_HC at hi; omega
                have hidx : wctAuthHiBase j + i / 2 < 20 := by unfold wctAuthHiBase WCT_K at *; omega
                rw [hA _ hidx]
                have hltNew : 4 * j + i / 2 < (accAuthHi ++ packAuthHi authJ).length := by
                  rw [List.length_append, hlenA, packAuthHi_length]; omega
                rw [wctAuthHiBase, hpresA _ hltNew, getD_append_right accAuthHi _ _ false (by omega), hlenA,
                    show 4 * j + i / 2 - 4 * j = i / 2 by omega, packAuthHi_getD authJ ht]
                rw [show 2 * (i / 2) + 1 = i by omega]
              · exact hhiAuth
            rw [hchEq, hauthEq, hverTree]
            exact hihVer nodeLoFn hiBits hlo hA hC
      -- Analyze HT loop
      have htopEq0 : topRaw = (evalWithAnswerFn h (treehashM false (skSeedOf sk) 4 0 none none (htHeight 4) 0)).1 := by
        rw [hkg_th]
      have hhtInv : ∀ rem remPos curRoot accNodes accAuthHi accChainHi accCtrs resNodes resAuthHi resChainHi resCtrs,
          rem ≤ D_LAYERS →
          remPos < remPosBound rem →
          accNodes.length = htSigBase (D_LAYERS - rem) →
          accAuthHi.length = 4 * (D_LAYERS - rem) →
          accChainHi.length = htChainHiBase (D_LAYERS - rem) - 58 →
          accCtrs.length = D_LAYERS - rem →
          (rem = 0 → curRoot = topRaw) →
          evalWithAnswerFn h (signHtLoop (skSeedOf sk) rem remPos curRoot accNodes accAuthHi accChainHi accCtrs) =
            some (resNodes, resAuthHi, resChainHi, resCtrs) →
          resAuthHi.length = 20 ∧
          resChainHi.length = 58 ∧
          (∀ i < accNodes.length, resNodes.getD i 0 = accNodes.getD i 0) ∧
          (∀ i < accAuthHi.length, resAuthHi.getD i false = accAuthHi.getD i false) ∧
          (∀ i < accChainHi.length, resChainHi.getD i false = accChainHi.getD i false) ∧
          (∀ i < accCtrs.length, resCtrs.getD i 0 = accCtrs.reverse.getD i 0) ∧
          (∀ (hiBits : BitVec HI_BITS),
            (∀ i, i < 20 → hiBits.getLsbD (20 + i) = resAuthHi.getD i false) →
            (∀ i, i < 58 → hiBits.getLsbD (58 + i) = resChainHi.getD i false) →
            evalWithAnswerFn h (verifyHtLoop (fun k => nodeLo (resNodes.getD k.val 0)) hiBits
              (fun l => resCtrs.getD l.val 0) rem remPos curRoot) = some topRaw) := by
        intro rem
        induction rem with
        | zero =>
          intro remPos curRoot accNodes accAuthHi accChainHi accCtrs resNodes resAuthHi resChainHi resCtrs _ _ _ hlenA hlenCh _ htop hEq
          simp only [signHtLoop, evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at hEq
          rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
          simp only [D_LAYERS, Nat.sub_zero, htChainHiBase] at hlenA hlenCh
          refine ⟨hlenA, hlenCh, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => ?_⟩
          simp [verifyHtLoop, htop rfl]
        | succ rem ih =>
          intro remPos curRoot accNodes accAuthHi accChainHi accCtrs resNodes resAuthHi resChainHi resCtrs hrem hposB hlenN hlenA hlenCh hlenC _ hEq
          rw [signHtLoop, evalWithAnswerFn_bind] at hEq
          set l := D_LAYERS - (rem + 1)
          have hlLt : l < D_LAYERS := by dsimp only [l]; unfold D_LAYERS at hrem ⊢; omega
          have hlSucc : l + 1 = D_LAYERS - rem := by dsimp only [l]; unfold D_LAYERS at hrem ⊢; omega
          set hl := htHeight l
          set leaf := remPos % 2 ^ hl
          set tree := remPos / 2 ^ hl
          cases hs : evalWithAnswerFn h (searchLoop (fun c => wireHWots l tree leaf c curRoot) (decodeWots l) M_WOTS 0) with
          | none => rw [hs] at hEq; simp at hEq
          | some pWots =>
            rw [hs] at hEq
            rcases pWots with ⟨ctrL, vHt⟩
            obtain ⟨_, hctrLt, hdecWots⟩ := evalWithAnswerFn_searchLoop_some h _ _ M_WOTS 0 ctrL vHt hs
            obtain ⟨_, _, _, hvSum, hvOc⟩ := (decodeWots_some_iff l _ vHt).mp hdecWots
            dsimp only at hEq
            rw [evalWithAnswerFn_bind] at hEq
            set vf : Nat → Nat := fun ci => if h : ci < HT_L then (vHt ⟨ci, h⟩).val else 0
            have hsv : validSaveV false l (some vf) := by
              intro ci hci; simp only [treeL, treeMaxStep, Bool.false_eq_true, ↓reduceIte] at hci ⊢
              simp only [vf, hci, ↓reduceDIte]
              have := (vHt ⟨ci, hci⟩).isLt; simp only [HT_W]; omega
            have hdiv : leaf / 2 ^ hl = 0 := Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity))
            have hthAll := evalWithAnswerFn_treehashM_spec h false (skSeedOf sk) l tree (some leaf) (some vf) hsv hl 0
            generalize hthEq : evalWithAnswerFn h (treehashM false (skSeedOf sk) l tree (some leaf) (some vf) hl 0) = th at hEq
            rw [hthEq] at hthAll
            rcases th with ⟨nextRoot, authL, chainsL⟩
            obtain ⟨hlenChL, hlenAuthL, hhiChL, hhiAuthL, hverTree⟩ := hthAll.2 leaf vf rfl rfl hdiv
            dsimp only at hlenChL hlenAuthL hhiChL hhiAuthL hverTree hEq
            simp only [treeL, Bool.false_eq_true, ↓reduceIte] at hlenChL
            have hopEq : oddPrefix vf HT_L = wotsOddCount vHt := by
              unfold oddPrefix wotsOddCount HT_L
              apply Finset.card_bij (fun ci hci => ⟨ci, Finset.mem_range.mp (Finset.mem_filter.mp hci).1⟩)
              · intro ci hci
                have hm := Finset.mem_filter.mp hci
                have hlt : ci < 20 := Finset.mem_range.mp hm.1
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                simpa [vf, HT_L, hlt] using hm.2
              · intro a _ b _ heq'; exact congrArg Fin.val heq'
              · intro x hx
                refine ⟨x.val, ?_, Fin.eta x x.isLt⟩
                simp only [Finset.mem_filter, Finset.mem_range, x.isLt, true_and]
                simpa [vf, HT_L, x.isLt] using (Finset.mem_filter.mp hx).2
            have hoddLe : oddPrefix vf chainsL.length ≤ htHiCap l := by
              rw [hlenChL, hopEq]
              exact wotsOddCount_le_htHiCap hlLt hvSum hvOc
            have hcbGe : 58 ≤ htChainHiBase l := htChainHiBase_ge l hlLt
            have hnextLenN : (accNodes ++ chainsL ++ authL).length = htSigBase (D_LAYERS - rem) := by
              rw [← hlSucc, ← htSigBase_step l hlLt]
              simp [List.length_append, hlenN, hlenChL, hlenAuthL, hl]; omega
            have hnextLenA : (accAuthHi ++ packAuthHi authL).length = 4 * (D_LAYERS - rem) := by
              simp only [List.length_append, hlenA, packAuthHi_length]
              rw [← hlSucc]; omega
            have hnextLenCh : (accChainHi ++ packChainHi vf chainsL (htHiCap l)).length = htChainHiBase (D_LAYERS - rem) - 58 := by
              rw [List.length_append, hlenCh, packChainHi_length vf chainsL (htHiCap l) hoddLe,
                  ← hlSucc, ← htChainHiBase_step l hlLt]
              omega
            have hnextLenC : (BitVec.ofNat 23 ctrL :: accCtrs).length = D_LAYERS - rem := by
              simp only [List.length_cons, hlenC]; omega
            have htreeB : tree < remPosBound rem := by
              have hdivPow : remPosBound (rem + 1) = 2 ^ hl * remPosBound rem := by
                have hcases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 := by unfold D_LAYERS at hrem; omega
                rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
                  (simp only [remPosBound, hl, l, D_LAYERS, htHeight]; norm_num)
              exact Nat.div_lt_of_lt_mul (by rw [← hdivPow]; exact hposB)
            have htopNext : rem = 0 → nextRoot = topRaw := by
              intro hrem0
              subst hrem0
              have hl4 : l = 4 := by simp [l, D_LAYERS]
              have htree0 : tree = 0 := by simp [remPosBound] at htreeB; omega
              have htopEq := hthAll.1
              dsimp only at htopEq
              simp only [hl4, htree0, hl] at htopEq
              exact htopEq.trans htopEq0.symm
            obtain ⟨hfinA, hfinCh, hpresN, hpresA, hpresCh, hpresC, hihVer⟩ :=
              ih tree nextRoot (accNodes ++ chainsL ++ authL)
                (accAuthHi ++ packAuthHi authL) (accChainHi ++ packChainHi vf chainsL (htHiCap l))
                (BitVec.ofNat 23 ctrL :: accCtrs) resNodes resAuthHi resChainHi resCtrs
                (by omega) htreeB hnextLenN hnextLenA hnextLenCh hnextLenC htopNext hEq
            refine ⟨hfinA, hfinCh, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun hiBits hA hCh => ?_⟩
            · rw [hpresN i (by simp [List.length_append]; omega), List.append_assoc, getD_append_left _ _ i 0 hi]
            · rw [hpresA i (by simp [List.length_append]; omega), getD_append_left _ _ i false hi]
            · rw [hpresCh i (by simp [List.length_append]; omega), getD_append_left _ _ i false hi]
            · rw [hpresC i (by simp [List.length_cons]; omega), List.reverse_cons, getD_append_left _ _ i 0 (by simp [hi])]
            · rw [verifyHtLoop, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
              dsimp only
              have hctrGet : resCtrs.getD l 0 = BitVec.ofNat 23 ctrL := by
                rw [hpresC l (by simp [List.length_cons, hlenC, l])]
                rw [List.reverse_cons, getD_append_right _ _ l 0 (by simp [hlenC, l])]
                simp [hlenC, l]
              have hctrNat : (resCtrs.getD l 0).toNat = ctrL := by
                rw [hctrGet, BitVec.toNat_ofNat]
                exact Nat.mod_eq_of_lt (lt_trans hctrLt (by unfold M_WOTS; norm_num))
              have hdec' : decodeWots l (h (wireHWots l tree leaf (resCtrs.getD l 0).toNat curRoot)) = some vHt := by
                rw [hctrNat]; exact hdecWots
              have hcbLe : htChainHiBase l + htHiCap l ≤ 116 := htChainHiBase_add_le l hlLt
              have hsigLe : htSigBase l + HT_L + hl ≤ TOTAL_NODES := htSigBase_add_le l hlLt
              have hchk : checkHiZero hiBits (htChainHiBase l) (oddPrefix vf HT_L) (htHiCap l) = true := by
                rw [checkHiZero_iff]
                intro k hk1 hk2
                have hidx : htChainHiBase l - 58 + k < 58 := by omega
                have hadd : 58 + (htChainHiBase l - 58 + k) = htChainHiBase l + k := by omega
                rw [← hadd, hCh _ hidx]
                have hltNew : htChainHiBase l - 58 + k < (accChainHi ++ packChainHi vf chainsL (htHiCap l)).length := by
                  rw [List.length_append, hlenCh, packChainHi_length _ _ _ hoddLe]; omega
                rw [hpresCh _ hltNew, getD_append_right accChainHi _ _ false (by omega), hlenCh,
                    show htChainHiBase l - 58 + k - (htChainHiBase l - 58) = k by omega]
                exact packChainHi_getD_unused vf chainsL (htHiCap l) (by rw [hlenChL]; exact hk1) hk2
              rw [hdec']
              dsimp only
              rw [if_pos hchk, evalWithAnswerFn_bind]
              have hchEq : unpackChains (fun k => nodeLo (resNodes.getD k.val 0)) hiBits
                  (htSigBase l) (htChainHiBase l) HT_L vf = chainsL := by
                apply unpackChains_eq _ hiBits (htSigBase l) (htChainHiBase l) HT_L vf chainsL
                  hlenChL (by omega)
                · intro i hi
                  dsimp only
                  rw [hpresN (htSigBase l + i) (by simp [List.length_append, hlenN, hlenChL]; omega)]
                  rw [getD_append_left (accNodes ++ chainsL) authL _ 0 (by simp [List.length_append, hlenN, hlenChL]; omega)]
                  rw [getD_append_right accNodes chainsL _ 0 (by omega), hlenN, show htSigBase l + i - htSigBase l = i by omega]
                · intro i hi hev
                  have hopLt : oddPrefix vf i < htHiCap l :=
                    lt_of_lt_of_le (oddPrefix_lt_of_even vf hi hev) (by rw [← hlenChL]; exact hoddLe)
                  have hidx : htChainHiBase l - 58 + oddPrefix vf i < 58 := by omega
                  have hadd : 58 + (htChainHiBase l - 58 + oddPrefix vf i) = htChainHiBase l + oddPrefix vf i := by omega
                  rw [← hadd, hCh _ hidx]
                  have hltNew : htChainHiBase l - 58 + oddPrefix vf i < (accChainHi ++ packChainHi vf chainsL (htHiCap l)).length := by
                    rw [List.length_append, hlenCh, packChainHi_length _ _ _ hoddLe]; omega
                  rw [hpresCh _ hltNew, getD_append_right accChainHi _ _ false (by omega), hlenCh,
                      show htChainHiBase l - 58 + oddPrefix vf i - (htChainHiBase l - 58) = oddPrefix vf i by omega]
                  exact packChainHi_getD_even vf chainsL (htHiCap l) (by rw [hlenChL]; exact hi) hev
                · exact hhiChL
              have hauthEq : unpackAuth (fun k => nodeLo (resNodes.getD k.val 0)) hiBits
                  (htSigBase l + HT_L) (htAuthHiBase l) hl = authL := by
                apply unpackAuth_eq _ hiBits (htSigBase l + HT_L) (htAuthHiBase l) hl authL
                  hlenAuthL hsigLe
                · intro i hi
                  dsimp only
                  rw [hpresN (htSigBase l + HT_L + i) (by simp [List.length_append, hlenN, hlenChL, hlenAuthL]; omega)]
                  rw [getD_append_right (accNodes ++ chainsL) authL _ 0 (by simp [List.length_append, hlenN, hlenChL])]
                  simp only [List.length_append, hlenN, hlenChL, show htSigBase l + HT_L + i - (htSigBase l + HT_L) = i by omega]
                · intro i hi hodd
                  have ht : i / 2 < 4 := by
                    have : hl ≤ 9 := by unfold hl htHeight; split_ifs <;> omega
                    omega
                  have hidx : 4 * l + i / 2 < 20 := by unfold D_LAYERS at hlLt; omega
                  have hadd : 20 + (4 * l + i / 2) = htAuthHiBase l + i / 2 := by unfold htAuthHiBase; omega
                  rw [← hadd, hA _ hidx]
                  have hltNew : 4 * l + i / 2 < (accAuthHi ++ packAuthHi authL).length := by
                    rw [List.length_append, hlenA, packAuthHi_length]; omega
                  rw [hpresA _ hltNew, getD_append_right accAuthHi _ _ false (by omega), hlenA,
                      show 4 * l + i / 2 - 4 * l = i / 2 by omega, packAuthHi_getD authL ht]
                  rw [show 2 * (i / 2) + 1 = i by omega]
                · exact hhiAuthL
              rw [hchEq, hauthEq, hverTree]
              exact hihVer hiBits hA hCh
      -- Combine WCT and HT invariants on verifyIdeal
      have hwctAll := hwctInv WCT_K [] [] [] [] le_rfl (by simp [WCT_K, wctSigBase]) (by simp [WCT_K]) (by simp [WCT_K, wctChainHiBase])
      rw [hwctEq] at hwctAll
      obtain ⟨hwctLenN, hwctLenA, hwctLenC, _, _, _, hwctVer⟩ := hwctAll
      dsimp only at hwctLenN hwctLenA hwctLenC hwctVer
      have hposB5 : posBv.toNat < remPosBound D_LAYERS := by
        simpa [remPosBound, D_LAYERS] using posBv.isLt
      obtain ⟨hhtLenA, hhtLenCh, hhtPresN, _, _, _, hhtVer⟩ :=
        hhtInv D_LAYERS posBv.toNat frAns wctSigNodes [] [] [] allNodes htAuthHi htChainHi ctrsHt
          le_rfl hposB5 (by simpa [htSigBase, D_LAYERS] using hwctLenN) (by simp [D_LAYERS])
          (by simp [D_LAYERS, htChainHiBase]) (by simp [D_LAYERS]) (by simp [D_LAYERS]) hht
      rw [← hsg]
      unfold verifyIdeal
      simp only [decodeSig_encodeSig, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      have hftsNat : pSig.ctrFts.toNat = ctrFts := by
        simp only [pSig, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (lt_trans hctrFtsLt (by unfold M_FTS; norm_num))
      have hdecH' : decodeHMsg (h (wireHMsg pSig.ctrFts.toNat pSig.r msg)) = some (posBv, coords) := by
        rw [hftsNat]; exact hdecHMsg
      rw [hdecH']
      simp only [evalWithAnswerFn_bind]
      have hwctNodes : ∀ k : Fin TOTAL_NODES, k.val < 68 → pSig.nodeLo k = nodeLo (wctSigNodes.getD k.val 0) := by
        intro k hk
        simp only [pSig]
        rw [hhtPresN k.val (by rw [hwctLenN]; exact hk)]
      have hhiWctA : ∀ i, i < 20 → pSig.hiBits.getLsbD i = wctAuthHi.getD i false := by
        intro i hi
        simp only [pSig]
        rw [getLsbD_bitVecOfFn HI_BITS _ i (by unfold HI_BITS; omega)]
        simp only [allHi]
        rw [getD_append_left (wctAuthHi ++ htAuthHi ++ wctChainHi) htChainHi i false
            (by simp [List.length_append, hwctLenA, hhtLenA, hwctLenC]; omega)]
        rw [getD_append_left (wctAuthHi ++ htAuthHi) wctChainHi i false
            (by simp [List.length_append, hwctLenA, hhtLenA]; omega)]
        rw [getD_append_left wctAuthHi htAuthHi i false (by omega)]
      have hhiHtA : ∀ i, i < 20 → pSig.hiBits.getLsbD (20 + i) = htAuthHi.getD i false := by
        intro i hi
        simp only [pSig]
        rw [getLsbD_bitVecOfFn HI_BITS _ (20 + i) (by unfold HI_BITS; omega)]
        simp only [allHi]
        rw [getD_append_left (wctAuthHi ++ htAuthHi ++ wctChainHi) htChainHi (20 + i) false
            (by simp [List.length_append, hwctLenA, hhtLenA, hwctLenC]; omega)]
        rw [getD_append_left (wctAuthHi ++ htAuthHi) wctChainHi (20 + i) false
            (by simp [List.length_append, hwctLenA, hhtLenA]; omega)]
        rw [getD_append_right wctAuthHi htAuthHi (20 + i) false (by omega), hwctLenA]
        simp
      have hhiWctC : ∀ i, i < 18 → pSig.hiBits.getLsbD (40 + i) = wctChainHi.getD i false := by
        intro i hi
        simp only [pSig]
        rw [getLsbD_bitVecOfFn HI_BITS _ (40 + i) (by unfold HI_BITS; omega)]
        simp only [allHi]
        rw [getD_append_left (wctAuthHi ++ htAuthHi ++ wctChainHi) htChainHi (40 + i) false
            (by simp [List.length_append, hwctLenA, hhtLenA, hwctLenC]; omega)]
        rw [getD_append_right (wctAuthHi ++ htAuthHi) wctChainHi (40 + i) false
            (by simp [List.length_append, hwctLenA, hhtLenA])]
        simp only [List.length_append, hwctLenA, hhtLenA, show 40 + i - (20 + 20) = i by omega]
      have hhiHtC : ∀ i, i < 58 → pSig.hiBits.getLsbD (58 + i) = htChainHi.getD i false := by
        intro i hi
        simp only [pSig]
        rw [getLsbD_bitVecOfFn HI_BITS _ (58 + i) (by unfold HI_BITS; omega)]
        simp only [allHi]
        rw [getD_append_right (wctAuthHi ++ htAuthHi ++ wctChainHi) htChainHi (58 + i) false
            (by simp [List.length_append, hwctLenA, hhtLenA, hwctLenC])]
        simp only [List.length_append, hwctLenA, hhtLenA, hwctLenC, show 58 + i - (20 + 20 + 18) = i by omega]
      rw [hwctVer pSig.nodeLo pSig.hiBits hwctNodes hhiWctA hhiWctC]
      dsimp only
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_bind]
      change evalWithAnswerFn h (match evalWithAnswerFn h (verifyHtLoop pSig.nodeLo pSig.hiBits pSig.ctrsHt D_LAYERS posBv.toNat frAns) with
        | none => pure none
        | some tr => if tr.extractLsb' 0 128 = pk then pure (some ()) else pure none) = some ()
      rw [hhtVer pSig.hiBits hhiHtA hhiHtC]
      simp only [evalWithAnswerFn_pure, hkg, ↓reduceIte]

end ShrincsGolfCandidate.Wct5.Scheme
