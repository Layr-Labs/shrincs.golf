import ShrincsGolfCandidate.Params

/-!
# Domain-Separated Random Oracle Queries (Domains 0..11)

Every query is constructed from 64-bit little-endian words matching `Riscv.readBuffer` on
8-byte-aligned memory frames:
- Word 0: `[domain:8 | f1:8 | f2:16 | f3:32]`
- Word 1: `tree : Word` (or 0)
- Words 2..: payload words (zero-padded to a multiple of 64 bytes)

Because byte 0 of Word 0 is the domain tag `0..11`, all 12 domains are pairwise disjoint
and every constructor is injective on its bounded fields.
-/

namespace ShrincsGolfCandidate.Queries

open ShrincsGolf ShrincsGolfCandidate.Params

/-- Pack `m` little-endian 64-bit words into `8 * m` bytes. -/
def packWords {m : Nat} (ws : Fin m → U64) : Bytes (8 * m) :=
  BitVec.ofNat (8 * (8 * m)) (∑ i : Fin m, (ws i).toNat * 2 ^ (64 * i.val))

theorem packWords_sum_lt {m : Nat} (ws : Fin m → U64) :
    (∑ i : Fin m, (ws i).toNat * 2 ^ (64 * i.val)) < 2 ^ (64 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hlt := ih (fun i => ws i.castSucc)
    have hlast : (ws (Fin.last m)).toNat < 2 ^ 64 := (ws (Fin.last m)).isLt
    have hmul : (ws (Fin.last m)).toNat * 2 ^ (64 * m) ≤ (2 ^ 64 - 1) * 2 ^ (64 * m) :=
      Nat.mul_le_mul_right _ (by omega)
    have hpow : 2 ^ (64 * (m + 1)) = 2 ^ 64 * 2 ^ (64 * m) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hsub : 2 ^ (64 * m) + (2 ^ 64 - 1) * 2 ^ (64 * m) = 2 ^ 64 * 2 ^ (64 * m) := by
      have : 1 + (2 ^ 64 - 1) = 2 ^ 64 := by decide
      calc 2 ^ (64 * m) + (2 ^ 64 - 1) * 2 ^ (64 * m)
          = (1 + (2 ^ 64 - 1)) * 2 ^ (64 * m) := by ring
        _ = 2 ^ 64 * 2 ^ (64 * m) := by rw [this]
    simp only [Fin.val_castSucc, Fin.val_last] at *
    omega

/-- Extract the `i`-th 64-bit word from `packWords ws`. -/
def unpackWord {m : Nat} (b : Bytes (8 * m)) (i : Fin m) : U64 :=
  b.extractLsb' (64 * i.val) 64

theorem unpackWord_packWords {m : Nat} (ws : Fin m → U64) (i : Fin m) :
    unpackWord (packWords ws) i = ws i := by
  apply BitVec.eq_of_toNat_eq
  simp only [unpackWord, packWords, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat]
  have hlt : (∑ j : Fin m, (ws j).toNat * 2 ^ (64 * j.val)) < 2 ^ (8 * (8 * m)) := by
    rw [show 8 * (8 * m) = 64 * m by ring]
    exact packWords_sum_lt ws
  rw [Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow]
  -- Split sum into j < i, j = i, j > i
  have hsplit :
      (∑ j : Fin m, (ws j).toNat * 2 ^ (64 * j.val)) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i.val), (ws j).toNat * 2 ^ (64 * j.val)) +
      (ws i).toNat * 2 ^ (64 * i.val) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin m => i.val < j.val), (ws j).toNat * 2 ^ (64 * j.val)) := by
    have hunion :
        Finset.univ =
          (Finset.univ.filter (fun j : Fin m => j.val < i.val)) ∪
          ({i} ∪ Finset.univ.filter (fun j : Fin m => i.val < j.val)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        true_and, true_iff]
      rcases Nat.lt_trichotomy j.val i.val with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr h)
    have hd1 : Disjoint (Finset.univ.filter (fun j : Fin m => j.val < i.val))
        ({i} ∪ Finset.univ.filter (fun j : Fin m => i.val < j.val)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton] at hj1 hj2
      rcases hj2 with rfl | hgt <;> omega
    have hd2 : Disjoint ({i} : Finset (Fin m))
        (Finset.univ.filter (fun j : Fin m => i.val < j.val)) := by
      rw [Finset.disjoint_singleton_left]; simp
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
    omega
  rw [hsplit]
  -- Lower part < 2^(64 * i.val)
  have hlow :
      (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i.val), (ws j).toNat * 2 ^ (64 * j.val)) <
      2 ^ (64 * i.val) := by
    have hbij :
        (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i.val), (ws j).toNat * 2 ^ (64 * j.val)) =
        (∑ k : Fin i.val, (ws ⟨k.val, Nat.lt_trans k.isLt i.isLt⟩).toNat * 2 ^ (64 * k.val)) := by
      symm
      apply Finset.sum_nbij (fun k : Fin i.val => (⟨k.val, Nat.lt_trans k.isLt i.isLt⟩ : Fin m))
      · intro k _; exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.val, hj⟩, by simp, rfl⟩
      · intro k _; rfl
    rw [hbij]
    exact packWords_sum_lt _
  -- High part is divisible by 2^(64 * (i.val + 1))
  have hhigh_dvd :
      2 ^ (64 * (i.val + 1)) ∣
      (∑ j ∈ Finset.univ.filter (fun j : Fin m => i.val < j.val), (ws j).toNat * 2 ^ (64 * j.val)) := by
    apply Finset.dvd_sum
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    apply dvd_mul_of_dvd_right
    exact Nat.pow_dvd_pow 2 (by omega)
  obtain ⟨q, hq⟩ := hhigh_dvd
  rw [hq]
  have hpow1 : 2 ^ (64 * (i.val + 1)) = 2 ^ 64 * 2 ^ (64 * i.val) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hpow1]
  have hre :
      (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i.val), (ws j).toNat * 2 ^ (64 * j.val)) +
      (ws i).toNat * 2 ^ (64 * i.val) + 2 ^ 64 * 2 ^ (64 * i.val) * q =
      (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i.val), (ws j).toNat * 2 ^ (64 * j.val)) +
      ((ws i).toNat + 2 ^ 64 * q) * 2 ^ (64 * i.val) := by ring
  rw [hre, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlow, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ws i).isLt]

theorem packWords_inj {m : Nat} {w₁ w₂ : Fin m → U64}
    (h : packWords w₁ = packWords w₂) : w₁ = w₂ := by
  funext i
  have hi := congrArg (fun b => unpackWord b i) h
  simpa [unpackWord_packWords] using hi

/-- Build a `(k + 1)`-block query from `8 * (k + 1)` words. -/
def queryOfWords (k : Nat) (ws : Fin (8 * (k + 1)) → U64) : Query :=
  ⟨k, cast (by rw [show 8 * (8 * (k + 1)) = 64 * (k + 1) by ring]) (packWords ws)⟩

/-- Extract the `i`-th 64-bit word from a query (if `i < 8 * query.blocks`). -/
def queryWord (q : Query) (i : Nat) : U64 :=
  q.2.extractLsb' (64 * i) 64

theorem queryWord_queryOfWords {k : Nat} (ws : Fin (8 * (k + 1)) → U64)
    (i : Fin (8 * (k + 1))) :
    queryWord (queryOfWords k ws) i.val = ws i := by
  have hcast : ∀ {a b : Nat} (h : a = b) (x : Bytes a) (pos : Nat),
      (cast (congrArg Bytes h) x).extractLsb' pos 64 = x.extractLsb' pos 64 := by
    intro a b h; subst h; intro x pos; rfl
  unfold queryWord queryOfWords
  dsimp only
  have h1 := hcast (show 8 * (8 * (k + 1)) = 64 * (k + 1) by ring) (packWords ws) (64 * i.val)
  -- Use unpackWord_packWords
  have h2 : (packWords ws).extractLsb' (64 * i.val) 64 = ws i := unpackWord_packWords ws i
  exact h1.trans h2

/-- Pack header word 0: `[dom:8 | f1:8 | f2:16 | f3:32]`. -/
def hdr0 (dom f1 f2 f3 : Nat) : U64 :=
  BitVec.ofNat 64 (dom % 256 + (f1 % 256) * 2 ^ 8 + (f2 % 65536) * 2 ^ 16 + (f3 % 2 ^ 32) * 2 ^ 32)

def hdrDom (w : U64) : Nat := w.toNat % 256
def hdrF1 (w : U64) : Nat := (w.toNat >>> 8) % 256
def hdrF2 (w : U64) : Nat := (w.toNat >>> 16) % 65536
def hdrF3 (w : U64) : Nat := (w.toNat >>> 32) % 2 ^ 32

theorem hdrDom_hdr0 (dom f1 f2 f3 : Nat) : hdrDom (hdr0 dom f1 f2 f3) = dom % 256 := by
  unfold hdrDom hdr0
  simp only [BitVec.toNat_ofNat]
  have hlt : dom % 256 + f1 % 256 * 2 ^ 8 + f2 % 65536 * 2 ^ 16 + f3 % 2 ^ 32 * 2 ^ 32 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  omega

theorem hdrF1_hdr0 (dom f1 f2 f3 : Nat) : hdrF1 (hdr0 dom f1 f2 f3) = f1 % 256 := by
  unfold hdrF1 hdr0
  simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hlt : dom % 256 + f1 % 256 * 2 ^ 8 + f2 % 65536 * 2 ^ 16 + f3 % 2 ^ 32 * 2 ^ 32 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  omega

theorem hdrF2_hdr0 (dom f1 f2 f3 : Nat) : hdrF2 (hdr0 dom f1 f2 f3) = f2 % 65536 := by
  unfold hdrF2 hdr0
  simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hlt : dom % 256 + f1 % 256 * 2 ^ 8 + f2 % 65536 * 2 ^ 16 + f3 % 2 ^ 32 * 2 ^ 32 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  omega

theorem hdrF3_hdr0 (dom f1 f2 f3 : Nat) : hdrF3 (hdr0 dom f1 f2 f3) = f3 % 2 ^ 32 := by
  unfold hdrF3 hdr0
  simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hlt : dom % 256 + f1 % 256 * 2 ^ 8 + f2 % 65536 * 2 ^ 16 + f3 % 2 ^ 32 * 2 ^ 32 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  omega

/-- Extract domain byte from any query. -/
def queryDomain (q : Query) : Nat := hdrDom (queryWord q 0)

/-- Build a 1-block (8-word) query directly. -/
def query1 (w0 w1 w2 w3 w4 w5 w6 w7 : U64) : Query :=
  queryOfWords 0 fun i =>
    match i.val with
    | 0 => w0 | 1 => w1 | 2 => w2 | 3 => w3
    | 4 => w4 | 5 => w5 | 6 => w6 | _ => w7

theorem queryDomain_query1 (w0 w1 w2 w3 w4 w5 w6 w7 : U64) :
    queryDomain (query1 w0 w1 w2 w3 w4 w5 w6 w7) = hdrDom w0 := by
  unfold queryDomain query1
  rw [queryWord_queryOfWords (i := ⟨0, by decide⟩)]
  rfl

/-! ### The 12 Domain-Separated Query Constructors -/

/-- Domain 0: `R = H(0 || 0 || sk_prf || msg)[0..16]`. -/
def qPrfMsg (sk : SecretKey) (msg : Message) : Query :=
  query1 (hdr0 0 0 0 0) 0
    (wordOf256 sk 2) (wordOf256 sk 3)
    (wordOf256 msg 0) (wordOf256 msg 1) (wordOf256 msg 2) (wordOf256 msg 3)

/-- Domain 1: `(fors_sk_{2p}, fors_sk_{2p+1}) = H(1 || 0 || t*512+leaf0 || p || tree0 || sk)`. -/
def qPrfFors (tree0 leaf0 t pairIdx : Nat) (sk : SecretKey) : Query :=
  query1 (hdr0 1 0 (t * 512 + leaf0) pairIdx) (BitVec.ofNat 64 tree0)
    (wordOf256 sk 0) (wordOf256 sk 1) (wordOf256 sk 2) (wordOf256 sk 3) 0 0

/-- Domain 2: `(wots_sk_{2p}, wots_sk_{2p+1}) = H(2 || layer || leaf || p || tree || sk)`. -/
def qPrfWots (layer tree leaf pairIdx : Nat) (sk : SecretKey) : Query :=
  query1 (hdr0 2 layer leaf pairIdx) (BitVec.ofNat 64 tree)
    (wordOf256 sk 0) (wordOf256 sk 1) (wordOf256 sk 2) (wordOf256 sk 3) 0 0

/-- Domain 3: `M' = H(3 || 0 || pk || msg)` (256-bit prehash). -/
def qPrehash (pk : PublicKey) (msg : Message) : Query :=
  query1 (hdr0 3 0 0 0) 0
    (nodeLo pk) (nodeHi pk)
    (wordOf256 msg 0) (wordOf256 msg 1) (wordOf256 msg 2) (wordOf256 msg 3)

/-- Domain 4: `digest = H(4 || 0 || 0 || g_ctr || 0 || R || M')`. -/
def qMsgDigest (gCtr : Nat) (r : Node) (mHash : BitVec 256) : Query :=
  query1 (hdr0 4 0 0 gCtr) 0
    (nodeLo r) (nodeHi r)
    (wordOf256 mHash 0) (wordOf256 mHash 1) (wordOf256 mHash 2) (wordOf256 mHash 3)

/-- Domain 5: `d = H(5 || layer || leaf || wctr || tree || root)[0..16]`. -/
def qWotsDigest (layer tree leaf wctr : Nat) (root : Node) : Query :=
  query1 (hdr0 5 layer leaf wctr) (BitVec.ofNat 64 tree)
    (nodeLo root) (nodeHi root) 0 0 0 0

/-- Domain 6: FORS leaf hash `F_fors(tree0, leaf0, t, idx, sk_leaf)`. -/
def qForsLeaf (tree0 leaf0 t idx : Nat) (skLeaf : Node) : Query :=
  query1 (hdr0 6 0 (t * 512 + leaf0) idx) (BitVec.ofNat 64 tree0)
    (nodeLo skLeaf) (nodeHi skLeaf) 0 0 0 0

/-- Domain 7: FORS internal Merkle node `H_fors(tree0, leaf0, t, h, idx, left, right)`. -/
def qForsNode (tree0 leaf0 t h idx : Nat) (left right : Node) : Query :=
  query1 (hdr0 7 h (t * 512 + leaf0) idx) (BitVec.ofNat 64 tree0)
    (nodeLo left) (nodeHi left) (nodeLo right) (nodeHi right) 0 0

/-- Domain 8: FORS root compression `T_fors(tree0, leaf0, roots[0..8])` (3 blocks = 24 words). -/
def qForsCompress (tree0 leaf0 : Nat) (roots : Fin FORS_TREES → Node) : Query :=
  queryOfWords 2 fun i =>
    if i.val = 0 then hdr0 8 0 leaf0 0
    else if i.val = 1 then BitVec.ofNat 64 tree0
    else if h : i.val < 2 + 2 * FORS_TREES then
      let j := (i.val - 2) / 2
      have hj : j < FORS_TREES := by dsimp [j, FORS_TREES] at *; omega
      if (i.val - 2) % 2 = 0 then nodeLo (roots ⟨j, hj⟩) else nodeHi (roots ⟨j, hj⟩)
    else 0

/-- Domain 9: WOTS chain step `F_wots(layer, tree, leaf, chain, step, node)`. -/
def qWotsChain (layer tree leaf chain step : Nat) (node : Node) : Query :=
  query1 (hdr0 9 layer leaf (chain * 256 + step)) (BitVec.ofNat 64 tree)
    (nodeLo node) (nodeHi node) 0 0 0 0

/-- Domain 10: WOTS endpoint compression `T_wots(layer, tree, leaf, endpoints[0..20])` (6 blocks = 48 words). -/
def qWotsCompress (layer tree leaf : Nat) (endpoints : Fin WOTS_LEN → Node) : Query :=
  queryOfWords 5 fun i =>
    if i.val = 0 then hdr0 10 layer leaf 0
    else if i.val = 1 then BitVec.ofNat 64 tree
    else if h : i.val < 2 + 2 * WOTS_LEN then
      let j := (i.val - 2) / 2
      have hj : j < WOTS_LEN := by dsimp [j, WOTS_LEN] at *; omega
      if (i.val - 2) % 2 = 0 then nodeLo (endpoints ⟨j, hj⟩) else nodeHi (endpoints ⟨j, hj⟩)
    else 0

/-- Domain 11: XMSS internal Merkle node `H_xmss(layer, tree, h, idx, left, right)`. -/
def qXmssNode (layer tree h idx : Nat) (left right : Node) : Query :=
  query1 (hdr0 11 layer h idx) (BitVec.ofNat 64 tree)
    (nodeLo left) (nodeHi left) (nodeLo right) (nodeHi right) 0 0

@[simp] theorem queryDomain_qPrfMsg (sk : SecretKey) (msg : Message) :
    queryDomain (qPrfMsg sk msg) = 0 := by simp [qPrfMsg, queryDomain_query1, hdrDom_hdr0]

@[simp] theorem queryDomain_qPrfFors (tree0 leaf0 t p : Nat) (sk : SecretKey) :
    queryDomain (qPrfFors tree0 leaf0 t p sk) = 1 := by simp [qPrfFors, queryDomain_query1, hdrDom_hdr0]

@[simp] theorem queryDomain_qPrfWots (layer tree leaf p : Nat) (sk : SecretKey) :
    queryDomain (qPrfWots layer tree leaf p sk) = 2 := by simp [qPrfWots, queryDomain_query1, hdrDom_hdr0]

@[simp] theorem queryDomain_qPrehash (pk : PublicKey) (msg : Message) :
    queryDomain (qPrehash pk msg) = 3 := by simp [qPrehash, queryDomain_query1, hdrDom_hdr0]

@[simp] theorem queryDomain_qMsgDigest (gCtr : Nat) (r : Node) (mHash : BitVec 256) :
    queryDomain (qMsgDigest gCtr r mHash) = 4 := by simp [qMsgDigest, queryDomain_query1, hdrDom_hdr0]

@[simp] theorem queryDomain_qWotsDigest (layer tree leaf wctr : Nat) (root : Node) :
    queryDomain (qWotsDigest layer tree leaf wctr root) = 5 := by simp [qWotsDigest, queryDomain_query1, hdrDom_hdr0]

@[simp] theorem queryDomain_qForsLeaf (tree0 leaf0 t idx : Nat) (skLeaf : Node) :
    queryDomain (qForsLeaf tree0 leaf0 t idx skLeaf) = 6 := by simp [qForsLeaf, queryDomain_query1, hdrDom_hdr0]

@[simp] theorem queryDomain_qForsNode (tree0 leaf0 t h idx : Nat) (left right : Node) :
    queryDomain (qForsNode tree0 leaf0 t h idx left right) = 7 := by simp [qForsNode, queryDomain_query1, hdrDom_hdr0]

@[simp] theorem queryDomain_qForsCompress (tree0 leaf0 : Nat) (roots : Fin FORS_TREES → Node) :
    queryDomain (qForsCompress tree0 leaf0 roots) = 8 := by
  unfold queryDomain qForsCompress
  rw [queryWord_queryOfWords (i := ⟨0, by decide⟩)]
  simp [hdrDom_hdr0]

@[simp] theorem queryDomain_qWotsChain (layer tree leaf chain step : Nat) (node : Node) :
    queryDomain (qWotsChain layer tree leaf chain step node) = 9 := by simp [qWotsChain, queryDomain_query1, hdrDom_hdr0]

@[simp] theorem queryDomain_qWotsCompress (layer tree leaf : Nat) (endpoints : Fin WOTS_LEN → Node) :
    queryDomain (qWotsCompress layer tree leaf endpoints) = 10 := by
  unfold queryDomain qWotsCompress
  rw [queryWord_queryOfWords (i := ⟨0, by decide⟩)]
  simp [hdrDom_hdr0]

@[simp] theorem queryDomain_qXmssNode (layer tree h idx : Nat) (left right : Node) :
    queryDomain (qXmssNode layer tree h idx left right) = 11 := by simp [qXmssNode, queryDomain_query1, hdrDom_hdr0]

end ShrincsGolfCandidate.Queries
