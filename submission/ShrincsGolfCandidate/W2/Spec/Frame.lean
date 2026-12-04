import ShrincsGolfCandidate.W2.Spec.Params

/-!
# Wave 2 Framing, Little-Endian Bit Packing, and Domain-Separation Injectivity

Every oracle query carries a unique leading tag byte (`0x01..0x0B`) at byte `0`, followed by
8-byte-aligned address and payload fields, zero-padded to a fixed multiple of 64 bytes.

* `leCat` / `leCatVec`: little-endian bit concatenation with exact `extractLsb'` and injectivity
  lemmas, matching `ShrincsGolf.bytes` and RV64IM memory order.
* All 11 `Query` constructors (`qR`, `qHmsg`, `qPrf2Wots`, `qChain`, `qWotsPk`, `qXmssNode`,
  `qDigestC`, `qPrf2Fors`, `qForsLeaf`, `qForsNode`, `qForsRoots`), their exact block counts,
  `queryTag` lemmas, and full injectivity (including finite-width counter injectivity).
-/

namespace ShrincsGolfCandidate.W2.Spec
open ShrincsGolf

/-! ### Little-endian bit concatenation -/

theorem bitVec_cast_inj {m n : Nat} (h : m = n) {a b : BitVec m} :
    BitVec.cast h a = BitVec.cast h b ↔ a = b := by
  subst h; rfl

/-- Concatenate `lo` (at bits `0..m-1`) and `hi` (at bits `m..m+n-1`), matching LE memory order. -/
def leCat {m n : Nat} (lo : BitVec m) (hi : BitVec n) : BitVec (m + n) :=
  BitVec.cast (Nat.add_comm n m) (hi ++ lo)

@[simp]
theorem getLsbD_leCat {m n : Nat} (lo : BitVec m) (hi : BitVec n) (i : Nat) :
    (leCat lo hi).getLsbD i = if i < m then lo.getLsbD i else hi.getLsbD (i - m) := by
  simp [leCat, BitVec.getLsbD_append]

@[simp]
theorem extractLsb'_leCat_left {m n : Nat} (lo : BitVec m) (hi : BitVec n) :
    (leCat lo hi).extractLsb' 0 m = lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi_lt
  simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, getLsbD_leCat, hi_lt,
    decide_true, Bool.true_and, ite_true]

@[simp]
theorem extractLsb'_leCat_right {m n : Nat} (lo : BitVec m) (hi : BitVec n) :
    (leCat lo hi).extractLsb' m n = hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi_lt
  have h1 : ¬ (m + i < m) := by omega
  simp only [BitVec.getLsbD_extractLsb', getLsbD_leCat, hi_lt, decide_true, Bool.true_and,
    h1, ite_false, Nat.add_sub_cancel_left]

theorem extractLsb'_leCat_of_le {m n s len : Nat} (lo : BitVec m) (hi : BitVec n)
    (h : s + len ≤ m) :
    (leCat lo hi).extractLsb' s len = lo.extractLsb' s len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi_lt
  have hlt : s + i < m := by omega
  simp only [BitVec.getLsbD_extractLsb', getLsbD_leCat, hi_lt, decide_true, Bool.true_and,
    hlt, ite_true]

theorem extractLsb'_leCat_of_ge {m n s len : Nat} (lo : BitVec m) (hi : BitVec n)
    (h : m ≤ s) :
    (leCat lo hi).extractLsb' s len = hi.extractLsb' (s - m) len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi_lt
  have hge : ¬ (s + i < m) := by omega
  have heq : s + i - m = s - m + i := by omega
  simp only [BitVec.getLsbD_extractLsb', getLsbD_leCat, hi_lt, decide_true, Bool.true_and,
    hge, ite_false, heq]

theorem leCat_inj {m n : Nat} {a₁ a₂ : BitVec m} {b₁ b₂ : BitVec n} :
    leCat a₁ b₁ = leCat a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    constructor
    · have := congrArg (fun x => x.extractLsb' 0 m) h
      simpa using this
    · have := congrArg (fun x => x.extractLsb' m n) h
      simpa using this
  · rintro ⟨rfl, rfl⟩; rfl

theorem leCat_extractLsb' {m n : Nat} (x : BitVec (m + n)) :
    leCat (x.extractLsb' 0 m) (x.extractLsb' m n) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_leCat, BitVec.getLsbD_extractLsb']
  split_ifs with h
  · simp [h]
  · have hlt : i - m < n := by omega
    have hadd : m + (i - m) = i := by omega
    simp [hlt, hadd]

/-- Pack `k` fixed-width `BitVec w` entries in little-endian order (`f 0` at bits `0..w-1`). -/
def leCatVec {w : Nat} : {k : Nat} → (Fin k → BitVec w) → BitVec (k * w)
  | 0, _ => BitVec.cast (Nat.zero_mul w).symm (0#0)
  | k + 1, f =>
      BitVec.cast (by rw [Nat.succ_mul, Nat.add_comm])
        (leCat (f ⟨0, Nat.succ_pos k⟩) (leCatVec (fun i : Fin k => f i.succ)))

theorem getLsbD_leCatVec {w : Nat} :
    ∀ {k : Nat} (f : Fin k → BitVec w) (i : Nat),
      (leCatVec f).getLsbD i =
        if h : i < k * w then
          (f ⟨i / w, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩).getLsbD (i % w)
        else false
  | 0, f, i => by simp [leCatVec]
  | k + 1, f, i => by
      simp only [leCatVec, BitVec.getLsbD_cast, getLsbD_leCat]
      by_cases hw : w = 0
      · subst hw; simp
      · have hwpos : 0 < w := Nat.pos_of_ne_zero hw
        have hkw : (k + 1) * w = k * w + w := Nat.succ_mul k w
        by_cases hi : i < w
        · have hlt : i < (k + 1) * w := by omega
          have hdiv : i / w = 0 := Nat.div_eq_of_lt hi
          have hmod : i % w = i := Nat.mod_eq_of_lt hi
          simp [hi, hlt, hdiv, hmod]
        · rw [if_neg hi, getLsbD_leCatVec]
          by_cases hlt : i - w < k * w
          · have hlt' : i < (k + 1) * w := by omega
            have hdiv : (i - w) / w + 1 = i / w := by
              have := Nat.div_eq_sub_div hwpos (by omega : w ≤ i)
              omega
            have hmod : (i - w) % w = i % w := by
              have := Nat.mod_eq_sub_mod (by omega : w ≤ i)
              omega
            simp only [hlt, dite_true, hlt', Fin.succ, hmod]
            congr 2
            exact Fin.ext hdiv
          · have hlt' : ¬ (i < (k + 1) * w) := by omega
            simp [hlt, hlt']

@[simp]
theorem extractLsb'_leCatVec {w k : Nat} (f : Fin k → BitVec w) (j : Fin k) :
    (leCatVec f).extractLsb' (j.val * w) w = f j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, getLsbD_leCatVec]
  have hw : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have hlt : j.val * w + i < k * w := by
    have h1 : (j.val + 1) * w ≤ k * w := Nat.mul_le_mul_right w j.isLt
    rw [Nat.succ_mul] at h1
    omega
  have hdiv : (j.val * w + i) / w = j.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hi, Nat.zero_add]
  have hmod : (j.val * w + i) % w = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  simp only [hlt, dite_true, hmod]
  congr 2
  exact Fin.ext hdiv

theorem leCatVec_inj {w k : Nat} {f g : Fin k → BitVec w} :
    leCatVec f = leCatVec g ↔ f = g := by
  constructor
  · intro h
    funext j
    have := congrArg (fun x => x.extractLsb' (j.val * w) w) h
    simpa using this
  · rintro rfl; rfl

theorem leCatVec_extractLsb' {w k : Nat} (x : BitVec (k * w)) :
    leCatVec (fun j : Fin k => x.extractLsb' (j.val * w) w) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_leCatVec, hi, dite_true, BitVec.getLsbD_extractLsb']
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | hp
    · simp at hi
    · exact hp
  have hmod : i % w < w := Nat.mod_lt i hw
  have hdm : i / w * w + i % w = i := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod i w
  simp [hmod, hdm]

/-! ### Domain tags -/

def TAG_R : Byte := 0x01#8
def TAG_HMSG : Byte := 0x02#8
def TAG_PRF2_WOTS : Byte := 0x03#8
def TAG_CHAIN : Byte := 0x04#8
def TAG_WOTSPK : Byte := 0x05#8
def TAG_XMSS_NODE : Byte := 0x06#8
def TAG_DIGESTC : Byte := 0x07#8
def TAG_PRF2_FORS : Byte := 0x08#8
def TAG_FORS_LEAF : Byte := 0x09#8
def TAG_FORS_NODE : Byte := 0x0A#8
def TAG_FORS_ROOTS : Byte := 0x0B#8

/-- Leading domain-separation tag byte (byte `0`) of any oracle query. -/
def queryTag (q : Query) : Byte :=
  q.2.extractLsb' 0 8

theorem query_ne_of_tag_ne {q₁ q₂ : Query} (h : queryTag q₁ ≠ queryTag q₂) : q₁ ≠ q₂ := by
  intro heq; exact h (congrArg queryTag heq)

/-! ### Uniform 16-byte address header -/

/-- Uniform 16-byte little-endian address frame:
* Word 0 (`bytes 0..7`): `tag[1] || layer[1] || treeAddr[6]`
* Word 1 (`bytes 8..15`): `fA[2] || fB[2] || fC[2] || fD[2]` -/
def addrHdr (tag layer : Byte) (treeAddr : BitVec 48) (fA fB fC fD : BitVec 16) : Bytes 16 :=
  BitVec.cast (by decide)
    (leCat (leCat tag (leCat layer treeAddr)) (leCat fA (leCat fB (leCat fC fD))))

theorem addrHdr_inj {t₁ t₂ l₁ l₂ : Byte} {tr₁ tr₂ : BitVec 48}
    {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : BitVec 16} :
    addrHdr t₁ l₁ tr₁ a₁ b₁ c₁ d₁ = addrHdr t₂ l₂ tr₂ a₂ b₂ c₂ d₂ ↔
      t₁ = t₂ ∧ l₁ = l₂ ∧ tr₁ = tr₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  simp only [addrHdr, bitVec_cast_inj, leCat_inj, and_assoc]

@[simp]
theorem extractLsb'_addrHdr_tag (tag layer : Byte) (treeAddr : BitVec 48)
    (fA fB fC fD : BitVec 16) :
    (addrHdr tag layer treeAddr fA fB fC fD).extractLsb' 0 8 = tag := by
  unfold addrHdr
  rw [BitVec.extractLsb'_cast, extractLsb'_leCat_of_le _ _ (by omega),
    extractLsb'_leCat_left]

/-! ### Helper to build 1-block `Query` values -/

private def mkBlock1 {p : Nat} (hdr : Bytes 16) (payload : BitVec p)
    (hp : 8 * 16 + p = 8 * (64 * (0 + 1)) := by decide) : Query :=
  ⟨0, BitVec.cast hp (leCat hdr payload)⟩

private theorem mkBlock1_inj {p : Nat} {hp : 8 * 16 + p = 8 * (64 * (0 + 1))}
    {h₁ h₂ : Bytes 16} {p₁ p₂ : BitVec p} :
    mkBlock1 h₁ p₁ hp = mkBlock1 h₂ p₂ hp ↔ h₁ = h₂ ∧ p₁ = p₂ := by
  simp only [mkBlock1, Sigma.mk.inj_iff, heq_eq_eq, true_and, bitVec_cast_inj, leCat_inj]

private theorem queryTag_mkBlock1 {p : Nat} (hdr : Bytes 16) (payload : BitVec p)
    (hp : 8 * 16 + p = 8 * (64 * (0 + 1))) :
    queryTag (mkBlock1 hdr payload hp) = hdr.extractLsb' 0 8 := by
  simp only [queryTag, mkBlock1, BitVec.extractLsb'_cast]
  exact extractLsb'_leCat_of_le hdr payload (by omega)

/-! ### All 11 domain-separated `Query` constructors -/

/-- `0x01` (2 blocks): randomizer `R = H(0x01 || 0[7] || sk[32] || msg[32] || 0[56])[0..17)`. -/
def qR (sk : SecretKey) (msg : Message) : Query :=
  ⟨1, BitVec.cast (by decide)
    (leCat (leCat TAG_R (0#56)) (leCat sk (leCat msg (0#448))))⟩

/-- Packed 20-byte wire field `RC = powCtr[0,26) || R[0,134)` (little-endian bit order). -/
def rcEncode (powCtr : Bytes 4) (r : Bytes 17) : Bytes 20 :=
  BitVec.cast (by decide) (leCat (powCtr.extractLsb' 0 26) (r.extractLsb' 0 134))

/-- `0x02` (1 block):
`H_msg(0x02 || 0[7] || ctr[0,26) || R[0,134) || ctr[26,32) || R[134,136) || 0[24 bits] || msg[32])`.
For in-range `ctr < 2^26`, `R < 2^134` this is exactly `0x02 || 0[7] || RC[20] || 0[4] || msg[32]`
(`qHmsg_eq_wire`), while staying injective in all `32 + 136` bits of `(ctr, R)`. -/
def qHmsg (powCtr : Bytes 4) (msg : Message) (r : Bytes 17) : Query :=
  ⟨0, BitVec.cast (by decide)
    (leCat (leCat TAG_HMSG (0#56))
      (leCat (powCtr.extractLsb' 0 26) (leCat (r.extractLsb' 0 134)
        (leCat (powCtr.extractLsb' 26 6) (leCat (r.extractLsb' 134 2) (leCat (0#24) msg))))))⟩

/-- `0x03` (1 block): WOTS+C 2-secret PRF `H(hdr(0x03, layer, treeIdx, leafIdx, pairIdx, 0, 0) || sk[32] || 0[16])`. -/
def qPrf2Wots (layer : Byte) (treeIdx : BitVec 48) (leafIdx pairIdx : BitVec 16)
    (sk : SecretKey) : Query :=
  mkBlock1 (addrHdr TAG_PRF2_WOTS layer treeIdx leafIdx pairIdx 0 0) (leCat sk (0#128))

/-- `0x04` (1 block): WOTS+C chain step `H(hdr(0x04, layer, treeIdx, leafIdx, chainIdx, step, 0) || node[16] || 0[32])`. -/
def qChain (layer : Byte) (treeIdx : BitVec 48) (leafIdx chainIdx step : BitVec 16)
    (node : Bytes 16) : Query :=
  mkBlock1 (addrHdr TAG_CHAIN layer treeIdx leafIdx chainIdx step 0) (leCat node (0#256))

/-- `0x05` (6 blocks): WOTS+C public-key compression `H(hdr(0x05, layer, treeIdx, leafIdx, 0, 0, 0) || pks[320] || 0[48])`. -/
def qWotsPk (layer : Byte) (treeIdx : BitVec 48) (leafIdx : BitVec 16)
    (pks : Fin 20 → Bytes 16) : Query :=
  ⟨5, BitVec.cast (by decide)
    (leCat (addrHdr TAG_WOTSPK layer treeIdx leafIdx 0 0 0) (leCat (leCatVec pks) (0#384)))⟩

/-- `0x06` (1 block): XMSS internal node `H(hdr(0x06, layer, treeIdx, height, nodeIdx, 0, 0) || left[16] || right[16] || 0[16])`. -/
def qXmssNode (layer : Byte) (treeIdx : BitVec 48) (height nodeIdx : BitVec 16)
    (left right : Bytes 16) : Query :=
  mkBlock1 (addrHdr TAG_XMSS_NODE layer treeIdx height nodeIdx 0 0)
    (leCat left (leCat right (0#128)))

/-- `0x07` (1 block): WOTS+C constant-sum digest `H(hdr(0x07, layer, treeIdx, leafIdx, 0, 0, 0) || msgRoot[16] || wotsCtr[3] || 0[29])`. -/
def qDigestC (layer : Byte) (treeIdx : BitVec 48) (leafIdx : BitVec 16)
    (msgRoot : Bytes 16) (wotsCtr : Bytes 3) : Query :=
  mkBlock1 (addrHdr TAG_DIGESTC layer treeIdx leafIdx 0 0 0)
    (leCat msgRoot (leCat wotsCtr (0#232)))

/-- `0x08` (1 block): FORS 2-secret PRF `H(hdr(0x08, 0, pos, forsTree, pairIdx, 0, 0) || sk[32] || 0[16])`. -/
def qPrf2Fors (pos : BitVec 48) (forsTree pairIdx : BitVec 16) (sk : SecretKey) : Query :=
  mkBlock1 (addrHdr TAG_PRF2_FORS 0 pos forsTree pairIdx 0 0) (leCat sk (0#128))

/-- `0x09` (1 block): FORS leaf `H(hdr(0x09, 0, pos, forsTree, leafIdx, 0, 0) || skVal[16] || 0[32])`. -/
def qForsLeaf (pos : BitVec 48) (forsTree leafIdx : BitVec 16) (skVal : Bytes 16) : Query :=
  mkBlock1 (addrHdr TAG_FORS_LEAF 0 pos forsTree leafIdx 0 0) (leCat skVal (0#256))

/-- `0x0A` (1 block): FORS internal node `H(hdr(0x0A, 0, pos, forsTree, height, nodeIdx, 0) || left[16] || right[16] || 0[16])`. -/
def qForsNode (pos : BitVec 48) (forsTree height nodeIdx : BitVec 16)
    (left right : Bytes 16) : Query :=
  mkBlock1 (addrHdr TAG_FORS_NODE 0 pos forsTree height nodeIdx 0)
    (leCat left (leCat right (0#128)))

/-- `0x0B` (3 blocks): FORS roots compression `H(hdr(0x0B, 0, pos, 0, 0, 0, 0) || roots[128] || 0[48])`. -/
def qForsRoots (pos : BitVec 48) (roots : Fin 8 → Bytes 16) : Query :=
  ⟨2, BitVec.cast (by decide)
    (leCat (addrHdr TAG_FORS_ROOTS 0 pos 0 0 0 0) (leCat (leCatVec roots) (0#384)))⟩

/-! ### Exact block counts -/

@[simp] theorem blocks_qR (sk msg) : (qR sk msg).blocks = 2 := rfl
@[simp] theorem blocks_qHmsg (c m r) : (qHmsg c m r).blocks = 1 := rfl
@[simp] theorem blocks_qPrf2Wots (l t lf p sk) : (qPrf2Wots l t lf p sk).blocks = 1 := rfl
@[simp] theorem blocks_qChain (l t lf ch st x) : (qChain l t lf ch st x).blocks = 1 := rfl
@[simp] theorem blocks_qWotsPk (l t lf pks) : (qWotsPk l t lf pks).blocks = 6 := rfl
@[simp] theorem blocks_qXmssNode (l t h n a b) : (qXmssNode l t h n a b).blocks = 1 := rfl
@[simp] theorem blocks_qDigestC (l t lf m c) : (qDigestC l t lf m c).blocks = 1 := rfl
@[simp] theorem blocks_qPrf2Fors (p ft pr sk) : (qPrf2Fors p ft pr sk).blocks = 1 := rfl
@[simp] theorem blocks_qForsLeaf (p ft lf v) : (qForsLeaf p ft lf v).blocks = 1 := rfl
@[simp] theorem blocks_qForsNode (p ft h n a b) : (qForsNode p ft h n a b).blocks = 1 := rfl
@[simp] theorem blocks_qForsRoots (p rts) : (qForsRoots p rts).blocks = 3 := rfl

/-! ### Domain-separation tag extraction -/

@[simp] theorem queryTag_qR (sk msg) : queryTag (qR sk msg) = TAG_R := by
  simp only [queryTag, qR, BitVec.extractLsb'_cast]
  rw [extractLsb'_leCat_of_le _ _ (by omega), extractLsb'_leCat_left]

@[simp] theorem queryTag_qHmsg (c m r) : queryTag (qHmsg c m r) = TAG_HMSG := by
  simp only [queryTag, qHmsg, BitVec.extractLsb'_cast]
  rw [extractLsb'_leCat_of_le _ _ (by omega), extractLsb'_leCat_left]

@[simp] theorem queryTag_qPrf2Wots (l t lf p sk) :
    queryTag (qPrf2Wots l t lf p sk) = TAG_PRF2_WOTS := by
  rw [qPrf2Wots, queryTag_mkBlock1, extractLsb'_addrHdr_tag]

@[simp] theorem queryTag_qChain (l t lf ch st x) :
    queryTag (qChain l t lf ch st x) = TAG_CHAIN := by
  rw [qChain, queryTag_mkBlock1, extractLsb'_addrHdr_tag]

@[simp] theorem queryTag_qWotsPk (l t lf pks) :
    queryTag (qWotsPk l t lf pks) = TAG_WOTSPK := by
  simp only [queryTag, qWotsPk, BitVec.extractLsb'_cast]
  rw [extractLsb'_leCat_of_le _ _ (by omega), extractLsb'_addrHdr_tag]

@[simp] theorem queryTag_qXmssNode (l t h n a b) :
    queryTag (qXmssNode l t h n a b) = TAG_XMSS_NODE := by
  rw [qXmssNode, queryTag_mkBlock1, extractLsb'_addrHdr_tag]

@[simp] theorem queryTag_qDigestC (l t lf m c) :
    queryTag (qDigestC l t lf m c) = TAG_DIGESTC := by
  rw [qDigestC, queryTag_mkBlock1, extractLsb'_addrHdr_tag]

@[simp] theorem queryTag_qPrf2Fors (p ft pr sk) :
    queryTag (qPrf2Fors p ft pr sk) = TAG_PRF2_FORS := by
  rw [qPrf2Fors, queryTag_mkBlock1, extractLsb'_addrHdr_tag]

@[simp] theorem queryTag_qForsLeaf (p ft lf v) :
    queryTag (qForsLeaf p ft lf v) = TAG_FORS_LEAF := by
  rw [qForsLeaf, queryTag_mkBlock1, extractLsb'_addrHdr_tag]

@[simp] theorem queryTag_qForsNode (p ft h n a b) :
    queryTag (qForsNode p ft h n a b) = TAG_FORS_NODE := by
  rw [qForsNode, queryTag_mkBlock1, extractLsb'_addrHdr_tag]

@[simp] theorem queryTag_qForsRoots (p rts) :
    queryTag (qForsRoots p rts) = TAG_FORS_ROOTS := by
  simp only [queryTag, qForsRoots, BitVec.extractLsb'_cast]
  rw [extractLsb'_leCat_of_le _ _ (by omega), extractLsb'_addrHdr_tag]

/-! ### Within-domain injectivity theorems -/

theorem qR_inj {sk₁ sk₂ : SecretKey} {m₁ m₂ : Message} :
    qR sk₁ m₁ = qR sk₂ m₂ ↔ sk₁ = sk₂ ∧ m₁ = m₂ := by
  simp only [qR, Sigma.mk.inj_iff, heq_eq_eq, true_and, bitVec_cast_inj, leCat_inj,
    and_true]

theorem eq_of_extractLsb'_split {w a b : Nat} (hab : a + b = w) {x y : BitVec w}
    (h1 : x.extractLsb' 0 a = y.extractLsb' 0 a) (h2 : x.extractLsb' a b = y.extractLsb' a b) :
    x = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases hia : i < a
  · have := congrArg (fun z => z.getLsbD i) h1
    simpa [BitVec.getLsbD_extractLsb', hia] using this
  · have := congrArg (fun z => z.getLsbD (i - a)) h2
    simpa [BitVec.getLsbD_extractLsb', show i - a < b by omega,
      show a + (i - a) = i by omega] using this

theorem qHmsg_inj {c₁ c₂ : Bytes 4} {m₁ m₂ : Message} {r₁ r₂ : Bytes 17} :
    qHmsg c₁ m₁ r₁ = qHmsg c₂ m₂ r₂ ↔ c₁ = c₂ ∧ m₁ = m₂ ∧ r₁ = r₂ := by
  constructor
  · intro h
    simp only [qHmsg, Sigma.mk.inj_iff, heq_eq_eq, true_and, bitVec_cast_inj, leCat_inj] at h
    obtain ⟨hc1, hr1, hc2, hr2, hm⟩ := h
    exact ⟨eq_of_extractLsb'_split (by decide) hc1 hc2, hm,
      eq_of_extractLsb'_split (by decide) hr1 hr2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem extractLsb'_hi_zero {w s n : Nat} (x : BitVec w) (hx : x.toNat < 2 ^ s) :
    x.extractLsb' s n = 0#n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hx]
  simp

/-- In-range `H_msg` frame equals the packed wire layout `0x02 || 0[7] || RC[20] || 0[4] || msg`. -/
theorem qHmsg_eq_wire {c : Bytes 4} {r : Bytes 17} (msg : Message)
    (hc : c.toNat < 2 ^ 26) (hr : r.toNat < 2 ^ 134) :
    qHmsg c msg r = ⟨0, BitVec.cast (by decide)
      (leCat (leCat TAG_HMSG (0#56)) (leCat (rcEncode c r) (leCat (0#32) msg)))⟩ := by
  have hcz : ∀ j, 26 ≤ j → c.getLsbD j = false := fun j hj => by
    unfold BitVec.getLsbD
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) hj))
  have hrz : ∀ j, 134 ≤ j → r.getLsbD j = false := fun j hj => by
    unfold BitVec.getLsbD
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) hj))
  unfold qHmsg
  apply congrArg (Sigma.mk 0)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [getLsbD_leCat, BitVec.getLsbD_cast, rcEncode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero]
  by_cases h1 : i < 64
  · simp [h1]
  by_cases h2 : i - 64 < 26
  · simp [h1, h2, show i - 64 < 160 by omega]
  by_cases h3 : i - 64 - 26 < 134
  · simp [h1, h2, h3, show i - 64 < 160 by omega]
  · simp only [h1, h2, h3, show ¬ i - 64 < 160 by omega, if_false]
    by_cases h5 : i - 64 - 160 < 32
    · simp only [h5, if_true]
      split_ifs with g1 g2 g3
      · rw [hcz _ (by omega), Bool.and_false]
      · rw [hrz _ (by omega), Bool.and_false]
      · rfl
      · omega
    · simp only [h5, if_false, show ¬ i - 64 - 26 - 134 < 6 by omega,
        show ¬ i - 64 - 26 - 134 - 6 < 2 by omega, show ¬ i - 64 - 26 - 134 - 6 - 2 < 24 by omega]
      rw [show i - 64 - 26 - 134 - 6 - 2 - 24 = i - 64 - 160 - 32 by omega]

theorem qPrf2Wots_inj {l₁ l₂ : Byte} {t₁ t₂ : BitVec 48} {lf₁ lf₂ p₁ p₂ : BitVec 16}
    {sk₁ sk₂ : SecretKey} :
    qPrf2Wots l₁ t₁ lf₁ p₁ sk₁ = qPrf2Wots l₂ t₂ lf₂ p₂ sk₂ ↔
      l₁ = l₂ ∧ t₁ = t₂ ∧ lf₁ = lf₂ ∧ p₁ = p₂ ∧ sk₁ = sk₂ := by
  simp only [qPrf2Wots, mkBlock1_inj, addrHdr_inj, leCat_inj, true_and, and_true, and_assoc]

theorem qChain_inj {l₁ l₂ : Byte} {t₁ t₂ : BitVec 48} {lf₁ lf₂ ch₁ ch₂ st₁ st₂ : BitVec 16}
    {x₁ x₂ : Bytes 16} :
    qChain l₁ t₁ lf₁ ch₁ st₁ x₁ = qChain l₂ t₂ lf₂ ch₂ st₂ x₂ ↔
      l₁ = l₂ ∧ t₁ = t₂ ∧ lf₁ = lf₂ ∧ ch₁ = ch₂ ∧ st₁ = st₂ ∧ x₁ = x₂ := by
  simp only [qChain, mkBlock1_inj, addrHdr_inj, leCat_inj, true_and, and_true, and_assoc]

theorem qWotsPk_inj {l₁ l₂ : Byte} {t₁ t₂ : BitVec 48} {lf₁ lf₂ : BitVec 16}
    {p₁ p₂ : Fin 20 → Bytes 16} :
    qWotsPk l₁ t₁ lf₁ p₁ = qWotsPk l₂ t₂ lf₂ p₂ ↔
      l₁ = l₂ ∧ t₁ = t₂ ∧ lf₁ = lf₂ ∧ p₁ = p₂ := by
  simp only [qWotsPk, Sigma.mk.inj_iff, heq_eq_eq, true_and, bitVec_cast_inj,
    leCat_inj, addrHdr_inj, leCatVec_inj, and_true, and_assoc]

theorem qXmssNode_inj {l₁ l₂ : Byte} {t₁ t₂ : BitVec 48} {h₁ h₂ n₁ n₂ : BitVec 16}
    {a₁ a₂ b₁ b₂ : Bytes 16} :
    qXmssNode l₁ t₁ h₁ n₁ a₁ b₁ = qXmssNode l₂ t₂ h₂ n₂ a₂ b₂ ↔
      l₁ = l₂ ∧ t₁ = t₂ ∧ h₁ = h₂ ∧ n₁ = n₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  simp only [qXmssNode, mkBlock1_inj, addrHdr_inj, leCat_inj, true_and, and_true, and_assoc]

theorem qDigestC_inj {l₁ l₂ : Byte} {t₁ t₂ : BitVec 48} {lf₁ lf₂ : BitVec 16}
    {m₁ m₂ : Bytes 16} {c₁ c₂ : Bytes 3} :
    qDigestC l₁ t₁ lf₁ m₁ c₁ = qDigestC l₂ t₂ lf₂ m₂ c₂ ↔
      l₁ = l₂ ∧ t₁ = t₂ ∧ lf₁ = lf₂ ∧ m₁ = m₂ ∧ c₁ = c₂ := by
  simp only [qDigestC, mkBlock1_inj, addrHdr_inj, leCat_inj, true_and, and_true, and_assoc]

theorem qPrf2Fors_inj {p₁ p₂ : BitVec 48} {ft₁ ft₂ pr₁ pr₂ : BitVec 16} {sk₁ sk₂ : SecretKey} :
    qPrf2Fors p₁ ft₁ pr₁ sk₁ = qPrf2Fors p₂ ft₂ pr₂ sk₂ ↔
      p₁ = p₂ ∧ ft₁ = ft₂ ∧ pr₁ = pr₂ ∧ sk₁ = sk₂ := by
  simp only [qPrf2Fors, mkBlock1_inj, addrHdr_inj, leCat_inj, true_and, and_true, and_assoc]

theorem qForsLeaf_inj {p₁ p₂ : BitVec 48} {ft₁ ft₂ lf₁ lf₂ : BitVec 16} {v₁ v₂ : Bytes 16} :
    qForsLeaf p₁ ft₁ lf₁ v₁ = qForsLeaf p₂ ft₂ lf₂ v₂ ↔
      p₁ = p₂ ∧ ft₁ = ft₂ ∧ lf₁ = lf₂ ∧ v₁ = v₂ := by
  simp only [qForsLeaf, mkBlock1_inj, addrHdr_inj, leCat_inj, true_and, and_true, and_assoc]

theorem qForsNode_inj {p₁ p₂ : BitVec 48} {ft₁ ft₂ h₁ h₂ n₁ n₂ : BitVec 16}
    {a₁ a₂ b₁ b₂ : Bytes 16} :
    qForsNode p₁ ft₁ h₁ n₁ a₁ b₁ = qForsNode p₂ ft₂ h₂ n₂ a₂ b₂ ↔
      p₁ = p₂ ∧ ft₁ = ft₂ ∧ h₁ = h₂ ∧ n₁ = n₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  simp only [qForsNode, mkBlock1_inj, addrHdr_inj, leCat_inj, true_and, and_true, and_assoc]

theorem qForsRoots_inj {p₁ p₂ : BitVec 48} {r₁ r₂ : Fin 8 → Bytes 16} :
    qForsRoots p₁ r₁ = qForsRoots p₂ r₂ ↔ p₁ = p₂ ∧ r₁ = r₂ := by
  simp only [qForsRoots, Sigma.mk.inj_iff, heq_eq_eq, true_and, bitVec_cast_inj,
    leCat_inj, addrHdr_inj, leCatVec_inj, and_true]

/-! ### Finite-width counter injectivity (Astra P0 catch #1) -/

theorem qHmsg_ctr_inj {c₁ c₂ : Nat} (h₁ : c₁ < 2 ^ 32) (h₂ : c₂ < 2 ^ 32)
    {m₁ m₂ : Message} {r₁ r₂ : Bytes 17}
    (heq : qHmsg (BitVec.ofNat 32 c₁) m₁ r₁ = qHmsg (BitVec.ofNat 32 c₂) m₂ r₂) :
    c₁ = c₂ ∧ m₁ = m₂ ∧ r₁ = r₂ := by
  obtain ⟨hc, hm, hr⟩ := qHmsg_inj.mp heq
  have hc' := congrArg BitVec.toNat hc
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at hc'
  exact ⟨hc', hm, hr⟩

theorem qDigestC_ctr_inj {c₁ c₂ : Nat} (h₁ : c₁ < 2 ^ 24) (h₂ : c₂ < 2 ^ 24)
    {l₁ l₂ : Byte} {t₁ t₂ : BitVec 48} {lf₁ lf₂ : BitVec 16} {m₁ m₂ : Bytes 16}
    (heq : qDigestC l₁ t₁ lf₁ m₁ (BitVec.ofNat 24 c₁) =
      qDigestC l₂ t₂ lf₂ m₂ (BitVec.ofNat 24 c₂)) :
    l₁ = l₂ ∧ t₁ = t₂ ∧ lf₁ = lf₂ ∧ m₁ = m₂ ∧ c₁ = c₂ := by
  obtain ⟨hl, ht, hlf, hm, hc⟩ := qDigestC_inj.mp heq
  have hc' := congrArg BitVec.toNat hc
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at hc'
  exact ⟨hl, ht, hlf, hm, hc'⟩

end ShrincsGolfCandidate.W2.Spec
