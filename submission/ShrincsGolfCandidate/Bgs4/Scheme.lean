import ShrincsGolfCandidate.Bgs4.Params
import ShrincsGolfCandidate.Bgs4.Wire
import ShrincsGolfCandidate.Bgs4.Codebook

/-!
# Bgs4-S1 (`Bgs4_S1_H37_b0_2998`) Functional Specification (`keygen`, `sign`, `verify`) & Canonical Codec

Defines the ideal `OracleComp HashSpec` programs for `Bgs4-S1` (`S = 2995` B, `184` 129-bit nodes, `22` of them narrow),
proves:
1. Canonical power-of-2 bitfield signature encoding/decoding bijectivity (zero `R117`, zero pad bits).
2. Exact deterministic compression counts for `keygen` (`388,607`), BGS-CC owner/graph (`979` / `501,311`),
   HT leaves/trees (`846` / `1336` / `1517`), and `verify` (`≤ 2,441 ≤ 2,459`).
3. Functional correctness (`honest_correct`: `signIdeal → verifyIdeal`).
-/

namespace ShrincsGolfCandidate.Bgs4.Scheme

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open scoped BigOperators

/-! ### Canonical 2,998-byte Signature Encoding / Decoding (Zero `R117`, Zero Pad Bits) -/

structure ParsedSig where
  r : BitVec 128
  nodes : Fin TOTAL_NODES → Node
  ctrFts : BitVec 26
  ctrsHt : Fin D_LAYERS → BitVec 24
  deriving DecidableEq

/-- A `ParsedSig` is encodable iff its counters fit their widths (`23` bits each). -/
def Encodable (p : ParsedSig) : Prop :=
  ∀ l : Fin D_LAYERS, (p.ctrsHt l).toNat < htMaxCtr l.val

/-- Clear the (untransmitted) high bits of the narrow nodes. -/
def sanitizeSig (p : ParsedSig) : ParsedSig :=
  { p with nodes := fun k => nz (sigNarrow k.val) (p.nodes k) }

/-- Bit `i` of the canonical 2,995-byte (`23,960`-bit) little-endian signature:
    - `[0, 128)`: `R` (`16` B)
    - `[128, 23680)`: `184 × 128`-bit node low halves (`2,944` B)
    - `[23680, 23842)`: the `162` high bits of the wide nodes (in node order)
    - `[23842, 23868)`: `ctrFts` (`26` b)
    - `[23868, 23891)`: `ctrsHt 0` (`23` b)
    - `[23891, 23914)`: `ctrsHt 1` (`23` b)
    - `[23914, 23937)`: `ctrsHt 2` (`23` b)
    - `[23937, 23960)`: `ctrsHt 3` (`23` b) -/
def sigBit (p : ParsedSig) (i : Nat) : Bool :=
  if i < 128 then p.r.getLsbD i
  else if i < 23680 then
    let k := (i - 128) / 128
    if hk : k < TOTAL_NODES then (nodeLo (p.nodes ⟨k, hk⟩)).getLsbD ((i - 128) % 128) else false
  else if i < 23842 then
    let k := hiNode (i - 23680)
    if hk : k < TOTAL_NODES then nodeHi (p.nodes ⟨k, hk⟩) else false
  else if i < 23868 then p.ctrFts.getLsbD (i - 23842)
  else if i < 23891 then (p.ctrsHt ⟨0, by decide⟩).getLsbD (i - 23868)
  else if i < 23914 then (p.ctrsHt ⟨1, by decide⟩).getLsbD (i - 23891)
  else if i < 23937 then (p.ctrsHt ⟨2, by decide⟩).getLsbD (i - 23914)
  else if i < 23960 then (p.ctrsHt ⟨3, by decide⟩).getLsbD (i - 23937)
  else false

def encodeSig (p : ParsedSig) : Bytes S_BYTES :=
  bitVecOfFn (8 * S_BYTES) (sigBit p)

def decodeSig (sig : Bytes S_BYTES) : Option ParsedSig :=
  some {
    r := sig.extractLsb' 0 128
    nodes := fun k =>
      mkNode (sig.extractLsb' (128 + 128 * k.val) 128)
        (if sigNarrow k.val then false else sig.getLsbD (23680 + hiPos k.val))
    ctrFts := sig.extractLsb' 23842 26
    ctrsHt := fun l =>
      match l with
      | ⟨0, _⟩ => (sig.extractLsb' 23868 23).setWidth 24
      | ⟨1, _⟩ => (sig.extractLsb' 23891 23).setWidth 24
      | ⟨2, _⟩ => (sig.extractLsb' 23914 23).setWidth 24
      | ⟨3, _⟩ => (sig.extractLsb' 23937 23).setWidth 24
  }

theorem getLsbD_encodeSig (p : ParsedSig) (i : Nat) (hi : i < 8 * S_BYTES) :
    (encodeSig p).getLsbD i = sigBit p i :=
  getLsbD_bitVecOfFn (8 * S_BYTES) (sigBit p) i hi

private theorem getLsbD_high_of_lt {x : BitVec 24} {n i : Nat} (hx : x.toNat < 2 ^ n) (hi : n ≤ i) :
    x.getLsbD i = false := by
  simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have : x.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))
  simp [this]

theorem decodeSig_encodeSig (p : ParsedSig) (hp : Encodable p) :
    decodeSig (encodeSig p) = some (sanitizeSig p) := by
  unfold decodeSig sanitizeSig
  congr 1
  rcases p with ⟨r, nodes, ctrFts, ctrsHt⟩
  dsimp only [Encodable] at hp ⊢
  have hr : (encodeSig ⟨r, nodes, ctrFts, ctrsHt⟩).extractLsb' 0 128 = r := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
    rw [getLsbD_encodeSig _ _ (by unfold S_BYTES; omega)]
    simp [sigBit, hi]
  have hnodes : (fun k : Fin TOTAL_NODES =>
      mkNode ((encodeSig ⟨r, nodes, ctrFts, ctrsHt⟩).extractLsb' (128 + 128 * k.val) 128)
        (if sigNarrow k.val then false
          else (encodeSig ⟨r, nodes, ctrFts, ctrsHt⟩).getLsbD (23680 + hiPos k.val))) =
        fun k => nz (sigNarrow k.val) (nodes k) := by
    funext k
    apply node_ext
    · rw [nodeLo_mkNode, nodeLo_nz]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
      have hlt : 128 + 128 * k.val + i < 8 * S_BYTES := by
        have := k.isLt; unfold TOTAL_NODES S_BYTES at *; omega
      rw [getLsbD_encodeSig _ _ hlt]
      unfold sigBit
      have h1 : ¬ (128 + 128 * k.val + i < 128) := by omega
      have h2 : 128 + 128 * k.val + i < 23680 := by
        have := k.isLt; unfold TOTAL_NODES at *; omega
      rw [if_neg h1, if_pos h2]; dsimp only
      have hdiv : (128 + 128 * k.val + i - 128) / 128 = k.val := by omega
      have hmod : (128 + 128 * k.val + i - 128) % 128 = i := by omega
      simp only [hdiv, hmod, k.isLt, ↓reduceDIte]
    · rw [nodeHi_mkNode, nodeHi_nz]
      cases hn : sigNarrow k.val
      · obtain ⟨hpl, hpk⟩ := hiPos_wide k.val k.isLt hn
        unfold HI_BITS at hpl
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hlt : 23680 + hiPos k.val < 8 * S_BYTES := by unfold S_BYTES; omega
        rw [getLsbD_encodeSig _ _ hlt]
        unfold sigBit
        have h1 : ¬ (23680 + hiPos k.val < 128) := by omega
        have h2 : ¬ (23680 + hiPos k.val < 23680) := by omega
        have h3 : 23680 + hiPos k.val < 23842 := by omega
        rw [if_neg h1, if_neg h2, if_pos h3]; dsimp only
        have hsub : 23680 + hiPos k.val - 23680 = hiPos k.val := by omega
        simp only [hsub, hpk, k.isLt, ↓reduceDIte, Bool.not_false, Bool.true_and]
      · simp
  have hfts : (encodeSig ⟨r, nodes, ctrFts, ctrsHt⟩).extractLsb' 23842 26 = ctrFts := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [getLsbD_encodeSig _ _ (by unfold S_BYTES; omega)]
    unfold sigBit
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    simp [show 23842 + i - 23842 = i by omega]
  have hht : (fun l : Fin D_LAYERS =>
      match l with
      | ⟨0, _⟩ => ((encodeSig ⟨r, nodes, ctrFts, ctrsHt⟩).extractLsb' 23868 23).setWidth 24
      | ⟨1, _⟩ => ((encodeSig ⟨r, nodes, ctrFts, ctrsHt⟩).extractLsb' 23891 23).setWidth 24
      | ⟨2, _⟩ => ((encodeSig ⟨r, nodes, ctrFts, ctrsHt⟩).extractLsb' 23914 23).setWidth 24
      | ⟨3, _⟩ => ((encodeSig ⟨r, nodes, ctrFts, ctrsHt⟩).extractLsb' 23937 23).setWidth 24) = ctrsHt := by
    funext l
    fin_cases l
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
      by_cases hi23 : i < 23
      · simp only [BitVec.getLsbD_extractLsb', hi23, decide_true, Bool.true_and]
        rw [getLsbD_encodeSig _ _ (by unfold S_BYTES; omega)]
        unfold sigBit
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        simp [show 23868 + i - 23868 = i by omega]
      · simp only [BitVec.getLsbD_extractLsb', hi23, decide_false, Bool.false_and]
        exact (getLsbD_high_of_lt (n := 23) (by simpa [htMaxCtr, htCtrBits] using hp ⟨0, by decide⟩) (by omega)).symm
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
      by_cases hi23 : i < 23
      · simp only [BitVec.getLsbD_extractLsb', hi23, decide_true, Bool.true_and]
        rw [getLsbD_encodeSig _ _ (by unfold S_BYTES; omega)]
        unfold sigBit
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos (by omega)]
        simp [show 23891 + i - 23891 = i by omega]
      · simp only [BitVec.getLsbD_extractLsb', hi23, decide_false, Bool.false_and]
        exact (getLsbD_high_of_lt (n := 23) (by simpa [htMaxCtr, htCtrBits] using hp ⟨1, by decide⟩) (by omega)).symm
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
      by_cases hi23 : i < 23
      · simp only [BitVec.getLsbD_extractLsb', hi23, decide_true, Bool.true_and]
        rw [getLsbD_encodeSig _ _ (by unfold S_BYTES; omega)]
        unfold sigBit
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        simp [show 23914 + i - 23914 = i by omega]
      · simp only [BitVec.getLsbD_extractLsb', hi23, decide_false, Bool.false_and]
        exact (getLsbD_high_of_lt (n := 23) (by simpa [htMaxCtr, htCtrBits] using hp ⟨2, by decide⟩) (by omega)).symm
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
      by_cases hi23 : i < 23
      · simp only [BitVec.getLsbD_extractLsb', hi23, decide_true, Bool.true_and]
        rw [getLsbD_encodeSig _ _ (by unfold S_BYTES; omega)]
        unfold sigBit
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        simp [show 23937 + i - 23937 = i by omega]
      · simp only [BitVec.getLsbD_extractLsb', hi23, decide_false, Bool.false_and]
        exact (getLsbD_high_of_lt (n := 23) (by simpa [htMaxCtr, htCtrBits] using hp ⟨3, by decide⟩) (by omega)).symm
  rw [hr, hnodes, hfts, hht]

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
  · by_cases h2 : i < 23680
    · have hk : (i - 128) / 128 < TOTAL_NODES := by unfold TOTAL_NODES; omega
      have hb : (i - 128) % 128 < 128 := Nat.mod_lt _ (by decide)
      have heq : 128 + 128 * ((i - 128) / 128) + (i - 128) % 128 = i := by omega
      simp [h1, h2, hk, nodeLo_mkNode, hb, heq]
    · by_cases h3 : i < 23842
      · obtain ⟨hk, hn, hp⟩ := hiNode_spec (i - 23680) (by unfold HI_BITS; omega)
        have heq : 23680 + hiPos (hiNode (i - 23680)) = i := by rw [hp]; omega
        simp [h1, h2, h3, hk, nodeHi_mkNode, hn, heq]
      · by_cases h4 : i < 23868
        · have hb : i - 23842 < 26 := by omega
          have heq : 23842 + (i - 23842) = i := by omega
          simp [h1, h2, h3, h4, hb, heq]
        · by_cases h5 : i < 23891
          · have hb : i - 23868 < 23 := by omega
            have heq : 23868 + (i - 23868) = i := by omega
            simp [h1, h2, h3, h4, h5, hb, show i - 23868 < 24 by omega, heq]
          · by_cases h6 : i < 23914
            · have hb : i - 23891 < 23 := by omega
              have heq : 23891 + (i - 23891) = i := by omega
              simp [h1, h2, h3, h4, h5, h6, hb, show i - 23891 < 24 by omega, heq]
            · by_cases h7 : i < 23937
              · have hb : i - 23914 < 23 := by omega
                have heq : 23914 + (i - 23914) = i := by omega
                simp [h1, h2, h3, h4, h5, h6, h7, hb, show i - 23914 < 24 by omega, heq]
              · have h8 : i < 23960 := by unfold S_BYTES at hi; omega
                have hb : i - 23937 < 23 := by omega
                have heq : 23937 + (i - 23937) = i := by omega
                simp [h1, h2, h3, h4, h5, h6, h7, h8, hb, show i - 23937 < 24 by omega, heq]

theorem decodeSig_inj {s1 s2 : Bytes S_BYTES} {p : ParsedSig}
    (h1 : decodeSig s1 = some p) (h2 : decodeSig s2 = some p) : s1 = s2 := by
  rw [← encodeSig_of_decodeSig h1, encodeSig_of_decodeSig h2]

theorem decodeSig_encodable {sig : Bytes S_BYTES} {p : ParsedSig}
    (h : decodeSig sig = some p) : Encodable p := by
  unfold decodeSig at h; injection h with hp; subst hp
  intro l
  · fin_cases l
    · simp only [htMaxCtr, htCtrBits, BitVec.toNat_setWidth]
      have hlt := (sig.extractLsb' 23868 23).isLt
      rw [Nat.mod_eq_of_lt (lt_trans hlt (by decide))]; exact hlt
    · simp only [htMaxCtr, htCtrBits, BitVec.toNat_setWidth]
      have hlt := (sig.extractLsb' 23891 23).isLt
      rw [Nat.mod_eq_of_lt (lt_trans hlt (by decide))]; exact hlt
    · simp only [htMaxCtr, htCtrBits, BitVec.toNat_setWidth]
      have hlt := (sig.extractLsb' 23914 23).isLt
      rw [Nat.mod_eq_of_lt (lt_trans hlt (by decide))]; exact hlt
    · simp only [htMaxCtr, htCtrBits, BitVec.toNat_setWidth]
      have hlt := (sig.extractLsb' 23937 23).isLt
      rw [Nat.mod_eq_of_lt (lt_trans hlt (by decide))]; exact hlt

theorem decodeSig_sanitize {sig : Bytes S_BYTES} {p : ParsedSig}
    (h : decodeSig sig = some p) : sanitizeSig p = p := by
  unfold decodeSig at h; injection h with hp; subst hp
  have hn : ∀ k : Fin TOTAL_NODES,
      nz (sigNarrow k.val) (mkNode (sig.extractLsb' (128 + 128 * k.val) 128)
        (if sigNarrow k.val then false else sig.getLsbD (23680 + hiPos k.val))) =
      mkNode (sig.extractLsb' (128 + 128 * k.val) 128)
        (if sigNarrow k.val then false else sig.getLsbD (23680 + hiPos k.val)) := by
    intro k; cases sigNarrow k.val <;> simp [nz, narrowNode, nodeLo_mkNode]
  simp only [sanitizeSig, hn]

/-! ### Core `OracleComp HashSpec` Helpers -/

def hQuery (q : Query) : OracleComp HashSpec (BitVec 256) := HashSpec.query q

/-- Generic fresh-counter search loop (exact match to RV64IM search loops). -/
def searchLoop {β : Type} (inputs : Nat → Query) (decode : BitVec 256 → Option β) :
    Nat → Nat → OracleComp HashSpec (Option (Nat × β))
  | 0, _ => pure none
  | fuel + 1, ctr => do
      let ans ← hQuery (inputs ctr)
      match decode ans with
      | some v => pure (some (ctr, v))
      | none => searchLoop inputs decode fuel (ctr + 1)

def sliceNodes (nodes : Fin TOTAL_NODES → Node) (start len : Nat) : List Node :=
  (List.range len).map fun i => if h : start + i < TOTAL_NODES then nodes ⟨start + i, h⟩ else 0

/-! ### Deterministic Compression Block Counter -/

/-- Exact total SHA-256 compression blocks spent by `oa` under deterministic hash function `h`. -/
def compBlocks (h : Hash) : {α : Type} → OracleComp HashSpec α → Nat
  | _, oa =>
    OracleComp.construct
      (fun _ => 0)
      (fun q _ k => q.blocks + k (h q))
      oa

@[simp] theorem compBlocks_pure (h : Hash) {α : Type} (a : α) :
    compBlocks h (pure a : OracleComp HashSpec α) = 0 := rfl

@[simp] theorem compBlocks_hQuery (h : Hash) (q : Query) :
    compBlocks h (hQuery q) = q.blocks := by
  change q.blocks + 0 = q.blocks; omega

theorem compBlocks_bind (h : Hash) {α β : Type} (oa : OracleComp HashSpec α)
    (f : α → OracleComp HashSpec β) :
    compBlocks h (oa >>= f) = compBlocks h oa + compBlocks h (f (evalWithAnswerFn h oa)) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [compBlocks]
  | query_bind q k ih =>
    change q.blocks + compBlocks h (k (h q) >>= f) =
      (q.blocks + compBlocks h (k (h q))) + compBlocks h (f (evalWithAnswerFn h (k (h q))))
    rw [ih (h q)]; omega

@[simp] theorem evalWithAnswerFn_hQuery (h : Hash) (q : Query) :
    evalWithAnswerFn h (hQuery q) = h q := rfl

/-! ### BGS-CC Ideal Primitives (`K = 1, L = 6, r = 8, b = 0, u = 6`) -/

/-- Apply `steps` BGS guard-chain steps starting from `start` on `nd`. -/
def bgsGuardChainM (pos layer owner depth nodeIdx : Nat) :
    Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, nd => pure nd
  | start, steps + 1, nd => do
      let ans ← hQuery (wireBgsGuard pos 0 layer owner depth nodeIdx start nd)
      bgsGuardChainM pos layer owner depth nodeIdx (start + 1) steps (ansNode ans)

theorem bgsGuardChainM_add (pos layer owner depth nodeIdx : Nat) :
    ∀ s1 s2 start nd,
      (do let mid ← bgsGuardChainM pos layer owner depth nodeIdx start s1 nd
          bgsGuardChainM pos layer owner depth nodeIdx (start + s1) s2 mid) =
      bgsGuardChainM pos layer owner depth nodeIdx start (s1 + s2) nd := by
  intro s1
  induction s1 with
  | zero => intro s2 start nd; simp [bgsGuardChainM]
  | succ s1 ih =>
    intro s2 start nd
    rw [show s1 + 1 + s2 = (s1 + s2) + 1 by omega]
    simp only [bgsGuardChainM, bind_assoc]
    congr 1; funext ans
    rw [show start + (s1 + 1) = (start + 1) + s1 by omega]
    exact ih s2 (start + 1) (ansNode ans)

/-- Run a BGS guard chain of length `cap`, optionally saving the intermediate node at `cap - e`. -/
def bgsGuardWithSave (pos layer owner depth nodeIdx cap : Nat)
    (saveE : Option Nat) (nd : Node) : OracleComp HashSpec (Node × Option Node) :=
  match saveE with
  | none => do
      let e ← bgsGuardChainM pos layer owner depth nodeIdx 0 cap nd
      pure (e, none)
  | some v => do
      let pre := cap - v
      let mid ← bgsGuardChainM pos layer owner depth nodeIdx 0 pre nd
      let e ← bgsGuardChainM pos layer owner depth nodeIdx pre v mid
      pure (e, some mid)

/-- Compute one BGS owner leaf (`leaf ∈ 0..63`): leaf guard (`depth = 6, cap = 5`) + `wireBgsLeaf`. -/
def bgsLeafOneM (pos layer owner leaf : Nat) (rNext : Option (List Node))
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (sd : Node) :
    OracleComp HashSpec (Node × Option Node) := do
  let saveE := match targetLeaf, cw with
    | some tl, some d => if tl = leaf then some (d ⟨6, by decide⟩).val else none
    | _, _ => none
  let (gEnd, sv) ← bgsGuardWithSave pos layer owner BGS_L leaf (bgsCap BGS_L) saveE sd
  let nextNd := rNext.map fun rs => rs.getD leaf 0
  let ans ← hQuery (wireBgsLeaf pos 0 layer owner leaf gEnd nextNd)
  pure (ansNode ans, sv)

/-- Merge two height-`h` children (`2*base`, `2*base + 1`) at depth `j = 5 - h`, running both
    edge guard chains (left then right) and saving the sibling's intermediate guard node if
    `targetLeaf` lies inside this subtree (`tl / 2^(h+1) = base`). -/
def bgsMergeEdgeM (pos layer owner h base : Nat)
    (targetLeaf : Option Nat) (cw : Option BgsDigits)
    (left right : Node) (svL svR : List Node) : OracleComp HashSpec (Node × List Node) := do
  let j := BGS_L - 1 - h
  let cap := bgsCap j
  let saveL := match targetLeaf, cw with
    | some tl, some d =>
        if hj : j < 7 then
          if tl / 2 ^ h = 2 * base + 1 then some (d ⟨j, hj⟩).val else none
        else none
    | _, _ => none
  let saveR := match targetLeaf, cw with
    | some tl, some d =>
        if hj : j < 7 then
          if tl / 2 ^ h = 2 * base then some (d ⟨j, hj⟩).val else none
        else none
    | _, _ => none
  let (gL, midL) ← bgsGuardWithSave pos layer owner j (2 * base) cap saveL left
  let (gR, midR) ← bgsGuardWithSave pos layer owner j (2 * base + 1) cap saveR right
  let ans ← hQuery (wireBgsNode pos 0 layer owner j base gL gR)
  let root := ansNode ans
  match targetLeaf with
  | none => pure (root, [])
  | some tl =>
      if tl / 2 ^ h = 2 * base then
        pure (root, (match midR with | some m => m :: svL | none => svL))
      else if tl / 2 ^ h = 2 * base + 1 then
        pure (root, (match midL with | some m => m :: svR | none => svR))
      else
        pure (root, [])

/-- Post-order recursive BGS owner subtree of height `k + 1` (`k = 0` is a 2-leaf pair calling
    one 2-in-1 `wireBgsPrf`; `k = 5, base = 0` is the full 64-leaf owner tree).
    Makes the exact same query sequence in the exact same order as `bgs4_ref.bgs_build_owner`.
    When `targetLeaf = some tl`, `cw = some d`, `tl / 2^(k+1) = base`, returns
    `saved = [edge_{5-k}, ..., edge_5, leaf]` (length `k + 2`). -/
def bgsOwnerSubtreeM (skSeed : BitVec 128) (pos layer owner : Nat) (rNext : Option (List Node))
    (targetLeaf : Option Nat) (cw : Option BgsDigits) :
    Nat → Nat → OracleComp HashSpec (Node × List Node)
  | 0, pair => do
      let prfAns ← hQuery (wireBgsPrf pos 0 layer owner pair skSeed)
      let s0 := seedNode (prfAns.extractLsb' 0 128)
      let s1 := seedNode (prfAns.extractLsb' 128 128)
      let (lNd, lSv) ← bgsLeafOneM pos layer owner (2 * pair) rNext targetLeaf cw s0
      let (rNd, rSv) ← bgsLeafOneM pos layer owner (2 * pair + 1) rNext targetLeaf cw s1
      let svL := match lSv with | some m => [m] | none => []
      let svR := match rSv with | some m => [m] | none => []
      bgsMergeEdgeM pos layer owner 0 pair targetLeaf cw lNd rNd svL svR
  | k + 1, base => do
      let (lNd, svL) ← bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw k (2 * base)
      let (rNd, svR) ← bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw k (2 * base + 1)
      bgsMergeEdgeM pos layer owner (k + 1) base targetLeaf cw lNd rNd svL svR

/-- Full 64-leaf BGS owner tree (`k = 5, base = 0`). -/
def bgsOwnerTreeM (skSeed : BitVec 128) (pos layer owner : Nat) (rNext : Option (List Node))
    (targetLeaf : Option Nat) (cw : Option BgsDigits) : OracleComp HashSpec (Node × List Node) :=
  bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw 5 0

/-- Build all `BGS_T = 64` owners of BGS layer `layer`, saving the 7 signature nodes of `openOwner`. -/
def bgsBuildLayerOwnersM (skSeed : BitVec 128) (pos layer : Nat) (rNext : Option (List Node))
    (openOwner : Nat) (targetLeaf : Nat) (cw : BgsDigits) :
    Nat → List Node → List Node → OracleComp HashSpec (List Node × List Node)
  | 0, roots, saved => pure (roots.reverse, saved)
  | rem + 1, roots, saved => do
      let owner := BGS_T - (rem + 1)
      let res ← bgsOwnerTreeM skSeed pos layer owner rNext
        (if owner = openOwner then some targetLeaf else none)
        (if owner = openOwner then some cw else none)
      let saved' := if owner = openOwner then res.2 else saved
      bgsBuildLayerOwnersM skSeed pos layer rNext openOwner targetLeaf cw rem (res.1 :: roots) saved'

/-- Build BGS layers `s = rem - 1` down to `0` bottom-up (`rem = 8` builds layers `7 .. 0`). -/
def bgsSignLayersM (skSeed : BitVec 128) (gd : GoodDigest) :
    Nat → Option (List Node) → List Node → OracleComp HashSpec (List Node × List Node)
  | 0, rNext, sigNodes => pure (rNext.getD [], sigNodes)
  | rem + 1, rNext, sigNodes => do
      let s := rem
      let openOwner :=
        if hs : s = 0 then gd.uIdx.val
        else if hsLt : s - 1 < BGS_R then (gd.leaves ⟨s - 1, hsLt⟩).val
        else 0
      let targetLeaf := if hsLt : s < BGS_R then (gd.leaves ⟨s, hsLt⟩).val else 0
      let cw := if hsLt : s < BGS_R then bgsUnrank (gd.ranks ⟨s, hsLt⟩) else bgsUnrank ⟨0, by decide⟩
      let (roots, layerSaved) ←
        bgsBuildLayerOwnersM skSeed gd.pos.toNat s rNext openOwner targetLeaf cw BGS_T [] []
      bgsSignLayersM skSeed gd rem (some roots) (sigNodes ++ layerSaved)

/-- Reduce one level of the `u = 6` layer-0 owner Merkle tree (pair adjacent nodes left-to-right). -/
def bgsMerklePairM (pos h : Nat) : Nat → List Node → List Node → OracleComp HashSpec (List Node)
  | _, [], acc => pure acc.reverse
  | _, [_], acc => pure acc.reverse
  | idx, a :: b :: rest, acc => do
      let ans ← hQuery (wireBgsMerkle pos 0 h idx a b)
      bgsMerklePairM pos h (idx + 1) rest (nz (bgsMerkleNarrow (h + 1)) (ansNode ans) :: acc)

/-- Reduce `2^rem` layer-0 owner roots via `rem` binary Merkle levels (`h0 .. h0 + rem - 1`),
    saving `cur[idx ^^^ 1]` at each level (`b = 0` → final root IS `forestRoot`). -/
def bgsMerkleReduceM (pos : Nat) :
    Nat → Nat → Nat → List Node → List Node → OracleComp HashSpec (Node × List Node)
  | 0, _, _, cur, auth => pure (cur.headD 0, auth.reverse)
  | rem + 1, h, idx, cur, auth => do
      let sib := cur.getD (idx ^^^ 1) 0
      let nxt ← bgsMerklePairM pos h 0 cur []
      bgsMerkleReduceM pos rem (h + 1) (idx / 2) nxt (sib :: auth)

/-- Full BGS-CC FTS signing (`501,311` blocks, `62` signature nodes). -/
def bgsSignFtsM (skSeed : BitVec 128) (gd : GoodDigest) : OracleComp HashSpec (Node × List Node) := do
  let (layer0Roots, layerSigNodes) ← bgsSignLayersM skSeed gd BGS_R none []
  let (forestRoot, uAuth) ← bgsMerkleReduceM gd.pos.toNat BGS_U 0 gd.uIdx.val layer0Roots []
  pure (forestRoot, layerSigNodes ++ uAuth)

/-- Verify `rem` levels of a BGS owner tree bottom-up starting at height `h0` (`j = 5 - h0`). -/
def bgsVerifyOwnerClimbM (pos layer owner : Nat) (cw : BgsDigits) (sigLayer : List Node) :
    Nat → Nat → Nat → Node → OracleComp HashSpec Node
  | 0, _, _, cur => pure cur
  | rem + 1, h0, idx, cur => do
      let j := BGS_L - 1 - h0
      let cap := bgsCap j
      let e := if hj : j < 7 then (cw ⟨j, hj⟩).val else 0
      let sibIdx := idx ^^^ 1
      let sibSig := sigLayer.getD j 0
      let gCur ← bgsGuardChainM pos layer owner j idx 0 cap cur
      let gSib ← bgsGuardChainM pos layer owner j sibIdx (cap - e) e sibSig
      let left := if idx % 2 = 0 then gCur else gSib
      let right := if idx % 2 = 0 then gSib else gCur
      let ans ← hQuery (wireBgsNode pos 0 layer owner j (idx / 2) left right)
      bgsVerifyOwnerClimbM pos layer owner cw sigLayer rem (h0 + 1) (idx / 2) (ansNode ans)

/-- Verify one BGS layer (`s ∈ 0..7`) given `childRoot : Option Node` (`none` at `s = 7`) and
    its 7 signature nodes `sigLayer`. -/
def bgsVerifyLayerM (pos layer owner leaf : Nat) (cw : BgsDigits)
    (childRoot : Option Node) (sigLayer : List Node) : OracleComp HashSpec Node := do
  let eLeaf := (cw ⟨6, by decide⟩).val
  let leafSig := sigLayer.getD BGS_L 0
  let gEnd ← bgsGuardChainM pos layer owner BGS_L leaf (bgsCap BGS_L - eLeaf) eLeaf leafSig
  let leafAns ← hQuery (wireBgsLeaf pos 0 layer owner leaf gEnd childRoot)
  bgsVerifyOwnerClimbM pos layer owner cw sigLayer BGS_L 0 leaf (ansNode leafAns)

/-- Verify BGS layers `s = rem - 1` down to `0` bottom-up (`rem = 8` verifies `7 .. 0`). -/
def bgsVerifyLayersM (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node) :
    Nat → Option Node → OracleComp HashSpec Node
  | 0, cur => pure (cur.getD 0)
  | rem + 1, childRoot => do
      let s := rem
      let owner :=
        if _ : s = 0 then gd.uIdx.val
        else if hsLt : s - 1 < BGS_R then (gd.leaves ⟨s - 1, hsLt⟩).val
        else 0
      let leaf := if hsLt : s < BGS_R then (gd.leaves ⟨s, hsLt⟩).val else 0
      let cw := if hsLt : s < BGS_R then bgsUnrank (gd.ranks ⟨s, hsLt⟩) else bgsUnrank ⟨0, by decide⟩
      let sigLayer := sliceNodes nodes (bgsLayerSigBase s) (BGS_L + 1)
      let nextRoot ← bgsVerifyLayerM gd.pos.toNat s owner leaf cw childRoot sigLayer
      bgsVerifyLayersM gd nodes rem (some nextRoot)

/-- Climb the `u = 6` layer-0 owner Merkle auth path bottom-up (`h = 0 .. 5`). -/
def bgsVerifyMerkleM (pos : Nat) :
    Nat → Nat → List Node → Node → OracleComp HashSpec Node
  | _, _, [], cur => pure cur
  | h, idx, sib0 :: rest, cur => do
      let sib := nz (bgsMerkleNarrow h) sib0
      let left := if idx % 2 = 0 then cur else sib
      let right := if idx % 2 = 0 then sib else cur
      let ans ← hQuery (wireBgsMerkle pos 0 h (idx / 2) left right)
      bgsVerifyMerkleM pos (h + 1) (idx / 2) rest (nz (bgsMerkleNarrow (h + 1)) (ansNode ans))

/-- Full BGS-CC FTS verification (`326` blocks, returns `forestRoot`). -/
def bgsVerifyFtsM (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node) : OracleComp HashSpec Node := do
  let owner0Root ← bgsVerifyLayersM gd nodes BGS_R none
  let uAuth := sliceNodes nodes BGS_OTREE_SIG_BASE BGS_U
  bgsVerifyMerkleM gd.pos.toNat 0 gd.uIdx.val uAuth owner0Root

/-! ### Hypertree WOTS+C Ideal Primitives (`d = 4, H = 37`, 0-Indexed `wireH` Height) -/

/-- HT chain-step vector of a WOTS+C codeword (digits beyond `htL l` are zero on valid codewords). -/
def htVf (v : WotsDigits) : Nat → Nat :=
  fun ci => if h : ci < 23 then (v ⟨ci, h⟩).val else 0

/-- Apply `steps` HT WOTS chain steps starting from `start` on `nd`. -/
def chainM (layer tree leaf chain : Nat) :
    Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, nd => pure nd
  | start, steps + 1, nd => do
      let ans ← hQuery (wireF layer tree leaf chain start nd)
      chainM layer tree leaf chain (start + 1) steps (ansNode ans)

theorem chainM_add (layer tree leaf chain : Nat) :
    ∀ s1 s2 start nd,
      (do let mid ← chainM layer tree leaf chain start s1 nd
          chainM layer tree leaf chain (start + s1) s2 mid) =
      chainM layer tree leaf chain start (s1 + s2) nd := by
  intro s1
  induction s1 with
  | zero => intro s2 start nd; simp [chainM]
  | succ s1 ih =>
    intro s2 start nd
    rw [show s1 + 1 + s2 = (s1 + s2) + 1 by omega]
    simp only [chainM, bind_assoc]
    congr 1; funext ans
    rw [show start + (s1 + 1) = (start + 1) + s1 by omega]
    exact ih s2 (start + 1) (ansNode ans)

/-- Run one HT chain and optionally save the intermediate node at step `maxStep - vf ci`. -/
def chainWithSave (layer tree leaf ci maxStep : Nat)
    (saveV : Option (Nat → Nat)) (s : Node) : OracleComp HashSpec (Node × Option Node) :=
  match saveV with
  | none => do
      let e ← chainM layer tree leaf ci 0 maxStep s
      pure (e, none)
  | some vf => do
      let v := vf ci
      let st := maxStep - v
      let mid ← chainM layer tree leaf ci 0 st s
      let e ← chainM layer tree leaf ci st v mid
      pure (e, some mid)

/-- Compute all `htL layer` chains of one HT leaf (2-in-1 PRF + constant 6-block `wireWotsLeaf`). -/
def leafM (skSeed : BitVec 128) (layer tree leaf : Nat)
    (saveV : Option (Nat → Nat)) : OracleComp HashSpec (Node × List Node) := do
  let L := htL layer
  let maxStep := htW layer - 1
  let numPairs := (L + 1) / 2
  let rec goPairs (pair : Nat) (rem : Nat) (ends saved : List Node) :
      OracleComp HashSpec (List Node × List Node) :=
    match rem with
    | 0 => pure (ends.reverse, saved.reverse)
    | rem + 1 => do
        let ans ← hQuery (wirePrfHt layer tree leaf pair skSeed)
        let s0 := seedNode (ans.extractLsb' 0 128)
        let s1 := seedNode (ans.extractLsb' 128 128)
        let (e0, sv0) ← chainWithSave layer tree leaf (2 * pair) maxStep saveV s0
        let ends1 := e0 :: ends
        let saved1 := match sv0 with | some nd => nd :: saved | none => saved
        if 2 * pair + 1 < L then do
          let (e1, sv1) ← chainWithSave layer tree leaf (2 * pair + 1) maxStep saveV s1
          let ends2 := e1 :: ends1
          let saved2 := match sv1 with | some nd => nd :: saved1 | none => saved1
          goPairs (pair + 1) rem ends2 saved2
        else
          goPairs (pair + 1) rem ends1 saved1
  let (endpoints, saved) ← goPairs 0 numPairs [] []
  let leafAns ← hQuery (wireWotsLeaf layer tree leaf endpoints)
  pure (nz (htNarrow layer 0) (ansNode leafAns), saved)

/-- Post-order recursive HT Merkle treehash (0-indexed merge height `h ∈ 0 .. height - 1` matching
    `bgs4_ref.ht_build_tree` and `LOCK_BGS4.md` §4.3). Returns `(root, authPath, savedChains)`. -/
def treehashM (skSeed : BitVec 128) (layer tree : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) :
    Nat → Nat → OracleComp HashSpec (Node × List Node × List Node)
  | 0, base => do
      let sv := match targetLeaf with
        | some tl => if tl = base then saveV else none
        | none => none
      let (nd, saved) ← leafM skSeed layer tree base sv
      pure (nd, [], saved)
  | h + 1, base => do
      let (left, authL, svL) ← treehashM skSeed layer tree targetLeaf saveV h (2 * base)
      let (right, authR, svR) ← treehashM skSeed layer tree targetLeaf saveV h (2 * base + 1)
      let ans ← hQuery (wireH layer tree base h left right)
      let root := nz (htNarrow layer (h + 1)) (ansNode ans)
      match targetLeaf with
      | none => pure (root, [], [])
      | some tl =>
          if tl / 2 ^ h = 2 * base then
            pure (root, authL ++ [right], svL)
          else if tl / 2 ^ h = 2 * base + 1 then
            pure (root, authR ++ [left], svR)
          else
            pure (root, [], [])

/-- Climb HT `auth` path bottom-to-top from `(h = 0, leafIdx, cur)` with 0-indexed `wireH` height. -/
def authClimbM (layer tree : Nat) :
    Nat → Nat → List Node → Node → OracleComp HashSpec Node
  | _, _, [], cur => pure cur
  | h, idx, sib0 :: rest, cur => do
      let sib := nz (htNarrow layer h) sib0
      let left := if idx % 2 = 0 then cur else sib
      let right := if idx % 2 = 0 then sib else cur
      let ans ← hQuery (wireH layer tree (idx / 2) h left right)
      authClimbM layer tree (h + 1) (idx / 2) rest (nz (htNarrow layer (h + 1)) (ansNode ans))

/-- Verify one HT leaf + auth path given `htL layer` chain nodes and `height` auth nodes. -/
def verifyTreeM (layer tree leaf _height : Nat)
    (vf : Nat → Nat) (chains auth : List Node) : OracleComp HashSpec Node := do
  let maxStep := htW layer - 1
  let rec goChains (ci : Nat) (cs : List Node) (acc : List Node) : OracleComp HashSpec (List Node) :=
    match cs with
    | [] => pure acc.reverse
    | c :: rest => do
        let v := vf ci
        let e ← chainM layer tree leaf ci (maxStep - v) v c
        goChains (ci + 1) rest (e :: acc)
  let endpoints ← goChains 0 chains []
  let leafAns ← hQuery (wireWotsLeaf layer tree leaf endpoints)
  authClimbM layer tree 0 leaf auth (nz (htNarrow layer 0) (ansNode leafAns))

/-! ### Top-Level Ideal Programs (`keygenIdeal`, `signIdeal`, `verifyIdeal`, `idealProgram`) -/

def skPrfOf (sk : SecretKey) : BitVec 128 := sk.extractLsb' 0 128
def skSeedOf (sk : SecretKey) : BitVec 128 := sk.extractLsb' 128 128

def keygenIdeal (sk : SecretKey) : OracleComp HashSpec (Option PublicKey) := do
  let (root, _, _) ← treehashM (skSeedOf sk) 3 0 none none (htHeight 3) 0
  pure (some (nodeLo root))

def signHtLoop (skSeed : BitVec 128) :
    Nat → Nat → Node → List Node → List (BitVec 24) →
    OracleComp HashSpec (Option (List Node × List (BitVec 24)))
  | 0, _, _, sigNodes, ctrs => pure (some (sigNodes, ctrs.reverse))
  | rem + 1, remPos, curRoot, sigNodes, ctrs => do
      let l := D_LAYERS - (rem + 1)
      let hl := htHeight l
      let leaf := remPos % 2 ^ hl
      let tree := remPos / 2 ^ hl
      let found ← searchLoop (fun c => wireHWots l tree leaf c curRoot) (decodeWots l) (htMaxCtr l) 0
      match found with
      | none => pure none
      | some (ctrL, vHt) => do
          let (nextRoot, authL, chainsL) ← treehashM skSeed l tree (some leaf) (some (htVf vHt)) hl 0
          signHtLoop skSeed rem tree nextRoot (sigNodes ++ chainsL ++ authL) (BitVec.ofNat 24 ctrL :: ctrs)

def signIdeal (input : SecretKey × Message) : OracleComp HashSpec (Option (Bytes S_BYTES)) := do
  let (sk, msg) := input
  let skPrf := skPrfOf sk
  let skSeed := skSeedOf sk
  let rAns ← hQuery (wirePrfMsg skPrf msg)
  let r := rAns.extractLsb' 0 128
  let found ← searchLoop (fun c => wireHMsg c r msg) decodeHMsg M_FTS 0
  match found with
  | none => pure none
  | some (ctrFts, gd) => do
      let (forestRoot, ftsSigNodes) ← bgsSignFtsM skSeed gd
      let htRes ← signHtLoop skSeed D_LAYERS gd.pos.toNat forestRoot ftsSigNodes []
      match htRes with
      | none => pure none
      | some (allNodes, ctrsHt) =>
          let p : ParsedSig := {
            r := r
            nodes := fun k => allNodes.getD k.val 0
            ctrFts := BitVec.ofNat 26 ctrFts
            ctrsHt := fun l => ctrsHt.getD l.val 0
          }
          pure (some (encodeSig p))

def verifyHtLoop (nodes : Fin TOTAL_NODES → Node) (ctrsHt : Fin D_LAYERS → BitVec 24) :
    Nat → Nat → Node → OracleComp HashSpec (Option Node)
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
      | some vHt => do
          let base := htSigBase l
          let chains := sliceNodes nodes base (htL l)
          let auth := sliceNodes nodes (base + htL l) hl
          let nextRoot ← verifyTreeM l tree leaf hl (htVf vHt) chains auth
          verifyHtLoop nodes ctrsHt rem tree nextRoot

def verifyIdeal (input : Message × PublicKey × Bytes S_BYTES) : OracleComp HashSpec (Option Unit) := do
  let (msg, pk, sig) := input
  match decodeSig sig with
  | none => pure none
  | some p => do
      let hAns ← hQuery (wireHMsg p.ctrFts.toNat p.r msg)
      match decodeHMsg hAns with
      | none => pure none
      | some gd => do
          let forestRoot ← bgsVerifyFtsM gd p.nodes
          let topRes ← verifyHtLoop p.nodes p.ctrsHt D_LAYERS gd.pos.toNat forestRoot
          match topRes with
          | none => pure none
          | some topRoot => if nodeLo topRoot = pk then pure (some ()) else pure none

def idealProgram : (p : Program) → Input bgs4Sizes p → OracleComp HashSpec (Option (Output bgs4Sizes p))
  | .keygen, sk => keygenIdeal sk
  | .sign, input => signIdeal input
  | .verify, input => verifyIdeal input

/-! ### Exact Compression Block Counts -/

theorem compBlocks_bgsGuardChainM (h : Hash) (pos layer owner depth nodeIdx : Nat) :
    ∀ steps start nd,
      compBlocks h (bgsGuardChainM pos layer owner depth nodeIdx start steps nd) = steps := by
  intro steps
  induction steps with
  | zero => intro _ _; simp [bgsGuardChainM]
  | succ steps ih =>
    intro start nd
    unfold bgsGuardChainM
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireBgsGuard, evalWithAnswerFn_hQuery, ih]
    omega

theorem compBlocks_bgsGuardWithSave (h : Hash) (pos layer owner depth nodeIdx cap : Nat)
    (saveE : Option Nat) (nd : Node) (hle : ∀ v, saveE = some v → v ≤ cap) :
    compBlocks h (bgsGuardWithSave pos layer owner depth nodeIdx cap saveE nd) = cap := by
  unfold bgsGuardWithSave
  cases saveE with
  | none => rw [compBlocks_bind, compBlocks_bgsGuardChainM, compBlocks_pure]; omega
  | some v =>
    have hv := hle v rfl
    rw [compBlocks_bind, compBlocks_bgsGuardChainM, compBlocks_bind, compBlocks_bgsGuardChainM,
      compBlocks_pure]
    omega

/-- Valid BGS codeword predicate (every `bgsUnrank r` satisfies this). -/
def validBgsCw (cw : Option BgsDigits) : Prop :=
  match cw with
  | none => True
  | some d => ∀ j : Fin 7, (d j).val ≤ bgsCap j.val

theorem validBgsCw_unrank (r : Fin BGS_N) : validBgsCw (some (bgsUnrank r)) :=
  fun j => bgsUnrank_cap r j

theorem compBlocks_bgsLeafOneM (h : Hash) (pos layer owner leaf : Nat) (rNext : Option (List Node))
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (hcw : validBgsCw cw) (sd : Node) :
    compBlocks h (bgsLeafOneM pos layer owner leaf rNext targetLeaf cw sd) = bgsCap BGS_L + 1 := by
  unfold bgsLeafOneM
  rw [compBlocks_bind, compBlocks_bgsGuardWithSave, compBlocks_bind, compBlocks_hQuery,
    blocks_wireBgsLeaf, compBlocks_pure]
  intro v hv
  cases targetLeaf <;> cases cw <;> simp at hv
  rcases hv with ⟨_, rfl⟩
  exact hcw ⟨6, by decide⟩

theorem compBlocks_bgsMergeEdgeM (h : Hash) (pos layer owner height base : Nat)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (hcw : validBgsCw cw)
    (left right : Node) (svL svR : List Node) :
    compBlocks h (bgsMergeEdgeM pos layer owner height base targetLeaf cw left right svL svR) =
      2 * bgsCap (BGS_L - 1 - height) + 1 := by
  unfold bgsMergeEdgeM
  rw [compBlocks_bind, compBlocks_bgsGuardWithSave, compBlocks_bind, compBlocks_bgsGuardWithSave,
    compBlocks_bind, compBlocks_hQuery, blocks_wireBgsNode]
  · have htail : ∀ (root : Node) (sv1 sv2 : List Node), compBlocks h (match targetLeaf with
        | none => pure (root, [])
        | some tl =>
            if tl / 2 ^ height = 2 * base then pure (root, sv1)
            else if tl / 2 ^ height = 2 * base + 1 then pure (root, sv2)
            else pure (root, [])) = 0 := by
      intro root _ _; cases targetLeaf with | none => rfl | some _ => dsimp only; split_ifs <;> rfl
    rw [htail]; omega
  · intro v hv
    cases targetLeaf <;> cases cw <;> simp at hv
    rcases hv with ⟨_, hj, rfl⟩
    exact hcw ⟨BGS_L - 1 - height, hj⟩
  · intro v hv
    cases targetLeaf <;> cases cw <;> simp at hv
    rcases hv with ⟨_, hj, rfl⟩
    exact hcw ⟨BGS_L - 1 - height, hj⟩

/-- Exact blocks of a BGS owner subtree of height `k + 1` (`k = 5` gives `979 = BGS_OWNER_BLOCKS`). -/
def bgsSubtreeBlocks : Nat → Nat
  | 0 => 22
  | k + 1 => 2 * bgsSubtreeBlocks k + 2 * bgsCap (BGS_L - 1 - (k + 1)) + 1

theorem compBlocks_bgsOwnerSubtreeM (h : Hash) (skSeed : BitVec 128) (pos layer owner : Nat)
    (rNext : Option (List Node)) (targetLeaf : Option Nat) (cw : Option BgsDigits)
    (hcw : validBgsCw cw) :
    ∀ k base,
      compBlocks h (bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw k base) =
        bgsSubtreeBlocks k := by
  intro k
  induction k with
  | zero =>
    intro base
    unfold bgsOwnerSubtreeM
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireBgsPrf,
      compBlocks_bind, compBlocks_bgsLeafOneM _ _ _ _ _ _ _ _ hcw,
      compBlocks_bind, compBlocks_bgsLeafOneM _ _ _ _ _ _ _ _ hcw,
      compBlocks_bgsMergeEdgeM _ _ _ _ _ _ _ _ hcw]
    decide
  | succ k ih =>
    intro base
    unfold bgsOwnerSubtreeM
    rw [compBlocks_bind, ih (2 * base), compBlocks_bind, ih (2 * base + 1),
      compBlocks_bgsMergeEdgeM _ _ _ _ _ _ _ _ hcw]
    simp only [bgsSubtreeBlocks]; omega

theorem compBlocks_bgsOwnerTreeM (h : Hash) (skSeed : BitVec 128) (pos layer owner : Nat)
    (rNext : Option (List Node)) (targetLeaf : Option Nat) (cw : Option BgsDigits)
    (hcw : validBgsCw cw) :
    compBlocks h (bgsOwnerTreeM skSeed pos layer owner rNext targetLeaf cw) = BGS_OWNER_BLOCKS := by
  rw [bgsOwnerTreeM, compBlocks_bgsOwnerSubtreeM h skSeed pos layer owner rNext targetLeaf cw hcw 5 0]
  decide

theorem compBlocks_bgsBuildLayerOwnersM (h : Hash) (skSeed : BitVec 128) (pos layer : Nat)
    (rNext : Option (List Node)) (openOwner targetLeaf : Nat) (cw : BgsDigits)
    (hcw : validBgsCw (some cw)) :
    ∀ rem roots saved,
      compBlocks h (bgsBuildLayerOwnersM skSeed pos layer rNext openOwner targetLeaf cw rem roots saved) =
        rem * BGS_OWNER_BLOCKS := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [bgsBuildLayerOwnersM]
  | succ rem ih =>
    intro roots saved
    unfold bgsBuildLayerOwnersM
    rw [compBlocks_bind, compBlocks_bgsOwnerTreeM h skSeed pos layer _ rNext _ _
      (by split_ifs; exact hcw; trivial), ih]
    ring

theorem compBlocks_bgsSignLayersM (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    ∀ rem rNext sigNodes,
      compBlocks h (bgsSignLayersM skSeed gd rem rNext sigNodes) =
        rem * (BGS_T * BGS_OWNER_BLOCKS) := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [bgsSignLayersM]
  | succ rem ih =>
    intro rNext sigNodes
    unfold bgsSignLayersM
    dsimp only
    have hcw : validBgsCw (some (if hsLt : rem < BGS_R then bgsUnrank (gd.ranks ⟨rem, hsLt⟩)
        else bgsUnrank ⟨0, by decide⟩)) := by
      split_ifs <;> exact validBgsCw_unrank _
    rw [compBlocks_bind, compBlocks_bgsBuildLayerOwnersM h skSeed gd.pos.toNat rem rNext _ _ _ hcw, ih]
    ring

theorem compBlocks_bgsMerklePairM (h : Hash) (pos height : Nat) :
    ∀ idx cur acc,
      compBlocks h (bgsMerklePairM pos height idx cur acc) = cur.length / 2 := by
  intro idx cur
  induction cur using List.twoStepInduction generalizing idx with
  | nil => intro _; simp [bgsMerklePairM]
  | singleton a => intro _; simp [bgsMerklePairM]
  | cons_cons a b rest ih =>
    intro acc
    unfold bgsMerklePairM
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireBgsMerkle, ih]
    simp only [List.length_cons]; omega

theorem length_bgsMerklePairM (h : Hash) (pos height : Nat) :
    ∀ idx cur acc,
      (evalWithAnswerFn h (bgsMerklePairM pos height idx cur acc)).length = acc.length + cur.length / 2 := by
  intro idx cur
  induction cur using List.twoStepInduction generalizing idx with
  | nil => intro _; simp [bgsMerklePairM]
  | singleton a => intro _; simp [bgsMerklePairM]
  | cons_cons a b rest ih =>
    intro acc
    unfold bgsMerklePairM
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, ih]
    simp only [List.length_cons]; omega

theorem compBlocks_bgsMerkleReduceM (h : Hash) (pos : Nat) :
    ∀ rem height idx cur auth, cur.length = 2 ^ rem →
      compBlocks h (bgsMerkleReduceM pos rem height idx cur auth) = 2 ^ rem - 1 := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _; simp [bgsMerkleReduceM]
  | succ rem ih =>
    intro height idx cur auth hlen
    unfold bgsMerkleReduceM
    rw [compBlocks_bind, compBlocks_bgsMerklePairM, hlen]
    have hlen' : (evalWithAnswerFn h (bgsMerklePairM pos height 0 cur [])).length = 2 ^ rem := by
      rw [length_bgsMerklePairM, List.length_nil, Nat.zero_add, hlen, pow_succ]; omega
    rw [ih _ _ _ _ hlen', pow_succ]
    have hpos : 1 ≤ 2 ^ rem := Nat.one_le_two_pow
    omega

theorem length_bgsBuildLayerOwnersM (h : Hash) (skSeed : BitVec 128) (pos layer : Nat)
    (rNext : Option (List Node)) (openOwner targetLeaf : Nat) (cw : BgsDigits) :
    ∀ rem roots saved,
      (evalWithAnswerFn h (bgsBuildLayerOwnersM skSeed pos layer rNext openOwner targetLeaf cw rem roots saved)).1.length =
        roots.length + rem := by
  intro rem
  induction rem with
  | zero => intro roots _; simp [bgsBuildLayerOwnersM]
  | succ rem ih =>
    intro roots saved
    unfold bgsBuildLayerOwnersM
    rw [evalWithAnswerFn_bind, ih]
    simp only [List.length_cons]; omega

theorem length_bgsSignLayersM_fst (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    ∀ rem rNext sigNodes, rem > 0 →
      (evalWithAnswerFn h (bgsSignLayersM skSeed gd rem rNext sigNodes)).1.length = BGS_T := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ rem ih =>
    intro rNext sigNodes _
    unfold bgsSignLayersM
    dsimp only
    rw [evalWithAnswerFn_bind]
    cases rem with
    | zero =>
      simp only [bgsSignLayersM, evalWithAnswerFn_pure, Option.getD_some]
      simpa using length_bgsBuildLayerOwnersM h skSeed gd.pos.toNat 0 rNext _ _ _ BGS_T [] []
    | succ rem' =>
      exact ih _ _ (by omega)

theorem compBlocks_bgsSignFtsM (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    compBlocks h (bgsSignFtsM skSeed gd) = BGS_GRAPH_BLOCKS := by
  unfold bgsSignFtsM
  rw [compBlocks_bind, compBlocks_bgsSignLayersM]
  have hlen : (evalWithAnswerFn h (bgsSignLayersM skSeed gd BGS_R none [])).1.length = 2 ^ BGS_U := by
    have := length_bgsSignLayersM_fst h skSeed gd BGS_R none [] (by decide)
    simpa [BGS_T, BGS_U] using this
  rw [compBlocks_bind, compBlocks_bgsMerkleReduceM h gd.pos.toNat BGS_U 0 gd.uIdx.val _ [] hlen,
    compBlocks_pure]
  decide

/-! ### Verify Block Counts (`bgsVerifyFtsM`, `verifyTreeM`, `verifyIdeal`) -/

theorem compBlocks_bgsVerifyOwnerClimbM (h : Hash) (pos layer owner : Nat)
    (cw : BgsDigits) (sigLayer : List Node) :
    ∀ rem h0 idx cur, h0 + rem ≤ BGS_L →
      compBlocks h (bgsVerifyOwnerClimbM pos layer owner cw sigLayer rem h0 idx cur) =
        ∑ k ∈ Finset.range rem,
          (bgsCap (BGS_L - 1 - (h0 + k)) + (cw ⟨BGS_L - 1 - (h0 + k), by unfold BGS_L at *; omega⟩).val + 1) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _; simp [bgsVerifyOwnerClimbM]
  | succ rem ih =>
    intro h0 idx cur hle
    unfold bgsVerifyOwnerClimbM
    dsimp only
    have hj : BGS_L - 1 - h0 < 7 := by unfold BGS_L at *; omega
    simp only [hj, ↓reduceDIte]
    rw [compBlocks_bind, compBlocks_bgsGuardChainM, compBlocks_bind, compBlocks_bgsGuardChainM,
      compBlocks_bind, compBlocks_hQuery, blocks_wireBgsNode, ih (h0 + 1) _ _ (by omega)]
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero]
    have hshift : (∑ k ∈ Finset.range rem,
        (bgsCap (BGS_L - 1 - (h0 + 1 + k)) + (cw ⟨BGS_L - 1 - (h0 + 1 + k), by unfold BGS_L; omega⟩).val + 1)) =
        ∑ k ∈ Finset.range rem,
        (bgsCap (BGS_L - 1 - (h0 + (k + 1))) + (cw ⟨BGS_L - 1 - (h0 + (k + 1)), by unfold BGS_L; omega⟩).val + 1) := by
      apply Finset.sum_congr rfl; intro k _
      have heq : h0 + 1 + k = h0 + (k + 1) := by omega
      simp only [heq]
    rw [hshift]; omega

theorem compBlocks_bgsVerifyLayerM (h : Hash) (pos layer owner leaf : Nat)
    (r : Fin BGS_N) (childRoot : Option Node) (sigLayer : List Node) :
    compBlocks h (bgsVerifyLayerM pos layer owner leaf (bgsUnrank r) childRoot sigLayer) = 40 := by
  unfold bgsVerifyLayerM
  rw [compBlocks_bind, compBlocks_bgsGuardChainM, compBlocks_bind, compBlocks_hQuery,
    blocks_wireBgsLeaf, compBlocks_bgsVerifyOwnerClimbM _ _ _ _ _ _ BGS_L 0 _ _ (by omega)]
  have hsum : (bgsUnrank r ⟨0, by decide⟩).val + (bgsUnrank r ⟨1, by decide⟩).val +
      (bgsUnrank r ⟨2, by decide⟩).val + (bgsUnrank r ⟨3, by decide⟩).val +
      (bgsUnrank r ⟨4, by decide⟩).val + (bgsUnrank r ⟨5, by decide⟩).val +
      (bgsUnrank r ⟨6, by decide⟩).val = 11 := by
    have h0 : (∑ j : Fin 7, (bgsUnrank r j).val) = BGS_E := bgsUnrank_sum r
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one] at h0
    have h0' : (bgsUnrank r ⟨0, by decide⟩).val + ((bgsUnrank r ⟨1, by decide⟩).val +
        ((bgsUnrank r ⟨2, by decide⟩).val + ((bgsUnrank r ⟨3, by decide⟩).val +
        ((bgsUnrank r ⟨4, by decide⟩).val + ((bgsUnrank r ⟨5, by decide⟩).val +
        (bgsUnrank r ⟨6, by decide⟩).val))))) = 11 := h0
    omega
  simp only [BGS_L, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.reduceAdd, Nat.reduceSub, bgsCap]
  omega

theorem compBlocks_bgsVerifyLayersM (h : Hash) (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node) :
    ∀ rem cur, rem ≤ BGS_R →
      compBlocks h (bgsVerifyLayersM gd nodes rem cur) = 40 * rem := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [bgsVerifyLayersM]
  | succ rem ih =>
    intro cur hrem
    unfold bgsVerifyLayersM
    dsimp only
    have hsLt : rem < BGS_R := by omega
    simp only [hsLt, ↓reduceDIte]
    rw [compBlocks_bind, compBlocks_bgsVerifyLayerM, ih _ (by omega)]
    omega

theorem compBlocks_bgsVerifyMerkleM (h : Hash) (pos : Nat) :
    ∀ auth height idx cur, compBlocks h (bgsVerifyMerkleM pos height idx auth cur) = auth.length := by
  intro auth
  induction auth with
  | nil => intro _ _ _; simp [bgsVerifyMerkleM]
  | cons sib rest ih =>
    intro height idx cur
    unfold bgsVerifyMerkleM
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireBgsMerkle, ih]
    simp; omega

theorem compBlocks_bgsVerifyFtsM (h : Hash) (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node) :
    compBlocks h (bgsVerifyFtsM gd nodes) = BGS_VERIFY_BLOCKS := by
  unfold bgsVerifyFtsM
  rw [compBlocks_bind, compBlocks_bgsVerifyLayersM h gd nodes BGS_R none le_rfl,
    compBlocks_bgsVerifyMerkleM]
  simp [sliceNodes, BGS_R, BGS_U, BGS_VERIFY_BLOCKS]

theorem compBlocks_chainM (h : Hash) (layer tree leaf chain : Nat) :
    ∀ steps start nd, compBlocks h (chainM layer tree leaf chain start steps nd) = steps := by
  intro steps
  induction steps with
  | zero => intro _ _; simp [chainM]
  | succ steps ih =>
    intro start nd
    unfold chainM
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireF, evalWithAnswerFn_hQuery, ih]
    omega

theorem compBlocks_authClimbM (h : Hash) (layer tree : Nat) :
    ∀ auth height idx cur, compBlocks h (authClimbM layer tree height idx auth cur) = auth.length := by
  intro auth
  induction auth with
  | nil => intro _ _ _; simp [authClimbM]
  | cons sib rest ih =>
    intro height idx cur
    unfold authClimbM
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireH, ih]
    simp; omega

theorem compBlocks_verifyTreeM (h : Hash) (layer tree leaf height : Nat)
    (vf : Nat → Nat) (chains auth : List Node) :
    compBlocks h (verifyTreeM layer tree leaf height vf chains auth) =
      (∑ i ∈ Finset.range chains.length, vf i) + 6 + auth.length := by
  unfold verifyTreeM
  rw [compBlocks_bind]
  have hgo : ∀ (cs : List Node) (ci : Nat) (acc : List Node),
      compBlocks h (verifyTreeM.goChains layer tree leaf vf (htW layer - 1) ci cs acc) =
        ∑ i ∈ Finset.range cs.length, vf (ci + i) := by
    intro cs
    induction cs with
    | nil => intro _ _; simp [verifyTreeM.goChains]
    | cons c rest ih =>
      intro ci acc
      unfold verifyTreeM.goChains
      rw [compBlocks_bind, compBlocks_chainM, ih (ci + 1), List.length_cons, Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hshift : (∑ i ∈ Finset.range rest.length, vf (ci + 1 + i)) =
          ∑ i ∈ Finset.range rest.length, vf (ci + (i + 1)) := by
        apply Finset.sum_congr rfl; intro i _; congr 1; omega
      rw [hshift]; omega
  rw [hgo chains 0 []]
  simp only [Nat.zero_add]
  rw [compBlocks_bind, compBlocks_hQuery, blocks_wireWotsLeaf, compBlocks_authClimbM]
  omega

private theorem sum_range_dite_fin {n : Nat} (f : Fin n → Nat) :
    (∑ i ∈ Finset.range n, if h : i < n then f ⟨i, h⟩ else 0) = ∑ i : Fin n, f i := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < n then f ⟨i, h⟩ else 0) n]
  simp

theorem htVf_sum_range23 (v : WotsDigits) : ∑ i ∈ Finset.range 23, htVf v i = wotsSum v := by
  unfold htVf wotsSum
  exact sum_range_dite_fin (fun i : Fin 23 => (v i).val)

private theorem sum_range_eq_of_zero_above (f : Nat → Nat) {m n : Nat} (hmn : m ≤ n)
    (hz : ∀ i, m ≤ i → i < n → f i = 0) :
    ∑ i ∈ Finset.range m, f i = ∑ i ∈ Finset.range n, f i := by
  have hsplit : n = m + (n - m) := by omega
  rw [hsplit, Finset.sum_range_add]
  have h0 : ∑ i ∈ Finset.range (n - m), f (m + i) = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    exact hz (m + i) (by omega) (by have := Finset.mem_range.mp hi; omega)
  rw [h0, Nat.add_zero]

theorem htVf_sum {l : Nat} {v : WotsDigits} (hv : wotsValid l v) :
    ∑ i ∈ Finset.range (htL l), htVf v i = htV l := by
  obtain ⟨_, hz, hs⟩ := hv
  rw [← hs, ← htVf_sum_range23]
  have hle : htL l ≤ 23 := by unfold htL; split <;> decide
  refine sum_range_eq_of_zero_above (htVf v) hle fun i hi1 hi2 => ?_
  simp only [htVf, hi2, ↓reduceDIte]
  exact hz ⟨i, hi2⟩ hi1

theorem htVf_le {l : Nat} {v : WotsDigits} (hv : wotsValid l v) (ci : Nat) (hci : ci < htL l) :
    htVf v ci ≤ htW l - 1 := by
  have h23 : ci < 23 := by unfold htL at hci; split at hci <;> omega
  have := hv.1 ⟨ci, h23⟩
  simp only [htVf, h23, ↓reduceDIte]
  omega

/-- Cumulative verify blocks of the top `rem` HT layers (`1 + htV l + 6 + htHeight l` per layer). -/
def htVerBound : Nat → Nat
  | 0 => 0
  | 1 => 699
  | 2 => 1322
  | 3 => 1718
  | _ => 2114

theorem compBlocks_verifyIdeal_le (h : Hash) (input : Message × PublicKey × Bytes S_BYTES) :
    compBlocks h (verifyIdeal input) ≤ VERIFY_MAX_BLOCKS := by
  rcases input with ⟨msg, pk, sig⟩
  unfold verifyIdeal
  dsimp only
  cases hdec : decodeSig sig with
  | none => dsimp only; simp
  | some p =>
    dsimp only
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireHMsg, evalWithAnswerFn_hQuery]
    cases hd : decodeHMsg (h (wireHMsg p.ctrFts.toNat p.r msg)) with
    | none => simp [VERIFY_MAX_BLOCKS]
    | some gd =>
      dsimp only
      rw [compBlocks_bind, compBlocks_bgsVerifyFtsM, compBlocks_bind]
      have hht : ∀ rem remPos curRoot, rem ≤ D_LAYERS →
          compBlocks h (verifyHtLoop p.nodes p.ctrsHt rem remPos curRoot) ≤ htVerBound rem := by
        intro rem
        induction rem with
        | zero => intro _ _ _; simp [verifyHtLoop, htVerBound]
        | succ rem ih =>
          intro remPos curRoot hrem
          have hcases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 := by unfold D_LAYERS at hrem; omega
          have hpos : 1 ≤ htVerBound (rem + 1) := by rcases hcases with rfl | rfl | rfl | rfl <;> decide
          simp only [verifyHtLoop]
          rw [compBlocks_bind, compBlocks_hQuery, blocks_wireHWots, evalWithAnswerFn_hQuery]
          cases hw : decodeWots (D_LAYERS - (rem + 1)) (h (wireHWots (D_LAYERS - (rem + 1))
              (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1)))
              (remPos % 2 ^ htHeight (D_LAYERS - (rem + 1)))
              (p.ctrsHt ⟨D_LAYERS - (rem + 1), by unfold D_LAYERS; omega⟩).toNat curRoot)) with
          | none => simp only [compBlocks_pure]; omega
          | some vHt =>
            dsimp only
            rw [compBlocks_bind, compBlocks_verifyTreeM]
            simp only [sliceNodes, List.length_map, List.length_range]
            rw [htVf_sum ((decodeWots_some_iff _ _ vHt).mp hw).2]
            refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left (ih _ _ (by omega)) _) 1) ?_
            rcases hcases with rfl | rfl | rfl | rfl <;> decide
      have hht4 := hht D_LAYERS gd.pos.toNat
        (evalWithAnswerFn h (bgsVerifyFtsM gd p.nodes)) le_rfl
      have hend : ∀ res : Option Node, compBlocks h (match res with
          | none => pure none
          | some topRoot => if nodeLo topRoot = pk then pure (some ()) else pure none) = 0 := by
        intro res; cases res with | none => rfl | some tr => dsimp only; split_ifs <;> rfl
      rw [hend]
      simp only [D_LAYERS, BGS_VERIFY_BLOCKS, VERIFY_MAX_BLOCKS, htVerBound] at hht4 ⊢
      omega

/-! ### Exact Block Counts for `leafM`, `treehashM`, `keygenIdeal` -/

def validSaveV (layer : Nat) (saveV : Option (Nat → Nat)) : Prop :=
  match saveV with
  | none => True
  | some vf => ∀ i < htL layer, vf i ≤ htW layer - 1

/-- Exact compressions of one HT leaf:
    layers 0, 1: `12 + 23·36 + 6 = 846`; layer 2: `10 + 20·66 + 6 = 1336`;
    layer 3: `10 + 19·79 + 6 = 1517`. -/
def htLeafBlocks : Nat → Nat
  | 0 => 846
  | 1 => 846
  | 2 => 1336
  | _ => 1517

theorem htVf_validSaveV {l : Nat} {v : WotsDigits} (hv : wotsValid l v) :
    validSaveV l (some (htVf v)) :=
  fun ci hci => htVf_le hv ci hci

theorem compBlocks_chainWithSave (h : Hash) (layer tree leaf ci maxStep : Nat)
    (saveV : Option (Nat → Nat)) (s : Node)
    (hle : ∀ vf, saveV = some vf → vf ci ≤ maxStep) :
    compBlocks h (chainWithSave layer tree leaf ci maxStep saveV s) = maxStep := by
  unfold chainWithSave
  cases saveV with
  | none => rw [compBlocks_bind, compBlocks_chainM, compBlocks_pure]; omega
  | some vf =>
    have hv := hle vf rfl
    rw [compBlocks_bind, compBlocks_chainM, compBlocks_bind, compBlocks_chainM, compBlocks_pure]
    omega

theorem compBlocks_leafM (h : Hash) (skSeed : BitVec 128) (layer tree leaf : Nat)
    (saveV : Option (Nat → Nat)) (hsv : validSaveV layer saveV) :
    compBlocks h (leafM skSeed layer tree leaf saveV) = htLeafBlocks layer := by
  unfold leafM
  dsimp only
  set L := htL layer
  set maxStep := htW layer - 1
  have hleOf : ∀ ci, ci < L → ∀ vf, saveV = some vf → vf ci ≤ maxStep := by
    intro ci hci vf hvf; subst hvf; exact hsv ci hci
  have hgo : ∀ rem pair ends saved,
      pair + rem = (L + 1) / 2 →
      compBlocks h (leafM.goPairs skSeed layer tree leaf saveV L maxStep pair rem ends saved) =
        rem + (L - 2 * pair) * maxStep := by
    intro rem
    induction rem with
    | zero =>
      intro pair ends saved hsum
      have hge : L ≤ 2 * pair := by omega
      simp [leafM.goPairs, Nat.sub_eq_zero_of_le hge]
    | succ rem ih =>
      intro pair ends saved hsum
      unfold leafM.goPairs
      have h0lt : 2 * pair < L := by omega
      rw [compBlocks_bind, compBlocks_hQuery, blocks_wirePrfHt,
        compBlocks_bind, compBlocks_chainWithSave _ _ _ _ _ _ _ _ (hleOf (2 * pair) h0lt)]
      dsimp only
      by_cases h1lt : 2 * pair + 1 < L
      · simp only [h1lt, ↓reduceIte]
        rw [compBlocks_bind, compBlocks_chainWithSave _ _ _ _ _ _ _ _ (hleOf (2 * pair + 1) h1lt)]
        rw [ih (pair + 1) _ _ (by omega)]
        have hsub : L - 2 * pair = (L - 2 * (pair + 1)) + 2 := by omega
        rw [hsub]; ring
      · simp only [h1lt, ↓reduceIte]
        rw [ih (pair + 1) _ _ (by omega)]
        have hsub1 : L - 2 * pair = 1 := by omega
        have hsub2 : L - 2 * (pair + 1) = 0 := by omega
        rw [hsub1, hsub2]; omega
  rw [compBlocks_bind, hgo ((L + 1) / 2) 0 [] [] (by omega),
    compBlocks_bind, compBlocks_hQuery, blocks_wireWotsLeaf, compBlocks_pure]
  simp only [L, maxStep, Nat.mul_zero, Nat.sub_zero]
  match layer with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | _ + 3 => simp only [htL, htW, htLeafBlocks]

theorem compBlocks_treehashM (h : Hash) (skSeed : BitVec 128) (layer tree : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) (hsv : validSaveV layer saveV) :
    ∀ height base,
      compBlocks h (treehashM skSeed layer tree targetLeaf saveV height base) =
        2 ^ height * htLeafBlocks layer + (2 ^ height - 1) := by
  intro height
  induction height with
  | zero =>
    intro base
    unfold treehashM
    rw [compBlocks_bind, compBlocks_pure, Nat.add_zero]
    have hsv' : validSaveV layer (match targetLeaf with | some tl => if tl = base then saveV else none | none => none) := by
      cases targetLeaf with
      | none => trivial
      | some tl =>
        by_cases heq : tl = base
        · simp only [heq, ↓reduceIte]; exact hsv
        · simp only [heq, ↓reduceIte]; trivial
    rw [compBlocks_leafM h skSeed layer tree base _ hsv']; simp
  | succ height ih =>
    intro base
    unfold treehashM
    rw [compBlocks_bind, ih (2 * base), compBlocks_bind, ih (2 * base + 1),
      compBlocks_bind, compBlocks_hQuery, blocks_wireH]
    have htail : ∀ (root left right : Node) (authL svL authR svR : List Node),
        compBlocks h (match targetLeaf with
          | none => pure (root, [], [])
          | some tl =>
              if tl / 2 ^ height = 2 * base then pure (root, authL ++ [right], svL)
              else if tl / 2 ^ height = 2 * base + 1 then pure (root, authR ++ [left], svR)
              else pure (root, [], [])) = 0 := by
      intro _ _ _ _ _ _ _; cases targetLeaf with | none => rfl | some _ => dsimp only; split_ifs <;> rfl
    rw [htail, pow_succ]
    have hpos : 1 ≤ 2 ^ height := Nat.one_le_two_pow
    have hmul : 2 ^ height * 2 * htLeafBlocks layer = 2 * (2 ^ height * htLeafBlocks layer) := by ring
    omega

theorem compBlocks_keygenIdeal (h : Hash) (sk : SecretKey) :
    compBlocks h (keygenIdeal sk) = KEYGEN_BLOCKS := by
  unfold keygenIdeal
  rw [compBlocks_bind, compBlocks_treehashM h (skSeedOf sk) 3 0 none none trivial (htHeight 3) 0]
  generalize evalWithAnswerFn h (treehashM (skSeedOf sk) 3 0 none none (htHeight 3) 0) = res
  rcases res with ⟨root, a, s⟩
  simp only [compBlocks_pure, htHeight, htLeafBlocks, KEYGEN_BLOCKS]
  norm_num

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

theorem sliceNodes_eq (nodes : Fin TOTAL_NODES → Node) (start len : Nat) (xs : List Node)
    (hlen : xs.length = len) (hbound : start + len ≤ TOTAL_NODES)
    (hget : ∀ i (hi : i < len), nodes ⟨start + i, by omega⟩ = xs.getD i 0) :
    sliceNodes nodes start len = xs := by
  apply List.ext_getElem
  · simp [sliceNodes, hlen]
  · intro i hi1 hi2
    have hilt : i < len := by simp [sliceNodes] at hi1; exact hi1
    simp only [sliceNodes, List.getElem_map, List.getElem_range]
    have hlt : start + i < TOTAL_NODES := by omega
    rw [dif_pos hlt, hget i hilt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
    rfl

private theorem getD_append_left {α : Type} [Inhabited α] (l1 l2 : List α) (i : Nat) (d : α)
    (hi : i < l1.length) : (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_right {α : Type} [Inhabited α] (l1 l2 : List α) (i : Nat) (d : α)
    (hi : l1.length ≤ i) : (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

/-! #### BGS-CC Functional Correctness -/

theorem evalWithAnswerFn_bgsGuardWithSave (h : Hash) (pos layer owner depth nodeIdx cap : Nat)
    (saveE : Option Nat) (nd : Node) (hle : ∀ v, saveE = some v → v ≤ cap) :
    let res := evalWithAnswerFn h (bgsGuardWithSave pos layer owner depth nodeIdx cap saveE nd)
    res.1 = evalWithAnswerFn h (bgsGuardChainM pos layer owner depth nodeIdx 0 cap nd) ∧
    (∀ v, saveE = some v → ∃ mid, res.2 = some mid ∧
      evalWithAnswerFn h (bgsGuardChainM pos layer owner depth nodeIdx (cap - v) v mid) = res.1) := by
  cases saveE with
  | none => simp [bgsGuardWithSave]
  | some v =>
    have hv := hle v rfl
    have hsplit : evalWithAnswerFn h (bgsGuardChainM pos layer owner depth nodeIdx (cap - v) v
        (evalWithAnswerFn h (bgsGuardChainM pos layer owner depth nodeIdx 0 (cap - v) nd))) =
        evalWithAnswerFn h (bgsGuardChainM pos layer owner depth nodeIdx 0 cap nd) := by
      have h1 := congrArg (evalWithAnswerFn h) (bgsGuardChainM_add pos layer owner depth nodeIdx (cap - v) v 0 nd)
      rw [evalWithAnswerFn_bind] at h1
      simpa [Nat.zero_add, Nat.sub_add_cancel hv] using h1
    refine ⟨by simp only [bgsGuardWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure]; exact hsplit,
      fun v' hv' => by
        injection hv' with hveq; subst hveq
        refine ⟨evalWithAnswerFn h (bgsGuardChainM pos layer owner depth nodeIdx 0 (cap - v) nd), ?_, ?_⟩
        · simp [bgsGuardWithSave]
        · simp only [bgsGuardWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure]⟩

private theorem two_mul_xor_one (n : Nat) : (2 * n) ^^^ 1 = 2 * n + 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i =>
    have h1 : (1 : Nat).testBit (i + 1) = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hgt : 1 < 2 ^ (i + 1) := by have := @Nat.one_le_two_pow i; rw [pow_succ]; omega
      simp [Nat.div_eq_of_lt hgt]
    rw [Nat.testBit_xor, h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
    congr 1; omega

private theorem two_mul_add_one_xor_one (n : Nat) : (2 * n + 1) ^^^ 1 = 2 * n := by
  rw [← two_mul_xor_one n, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem evalWithAnswerFn_bgsVerifyOwnerClimbM_add (h : Hash) (pos layer owner : Nat)
    (cw : BgsDigits) (sigLayer : List Node) :
    ∀ r1 r2 h0 idx cur,
      evalWithAnswerFn h (bgsVerifyOwnerClimbM pos layer owner cw sigLayer (r1 + r2) h0 idx cur) =
      evalWithAnswerFn h (bgsVerifyOwnerClimbM pos layer owner cw sigLayer r2 (h0 + r1) (idx / 2 ^ r1)
        (evalWithAnswerFn h (bgsVerifyOwnerClimbM pos layer owner cw sigLayer r1 h0 idx cur))) := by
  intro r1
  induction r1 with
  | zero => intro r2 h0 idx cur; simp [bgsVerifyOwnerClimbM]
  | succ r1 ih =>
    intro r2 h0 idx cur
    rw [show r1 + 1 + r2 = (r1 + r2) + 1 by omega]
    simp only [bgsVerifyOwnerClimbM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    rw [ih r2 (h0 + 1) (idx / 2), show h0 + 1 + r1 = h0 + (r1 + 1) by omega,
      Nat.div_div_eq_div_mul, show 2 * 2 ^ r1 = 2 ^ (r1 + 1) by rw [pow_succ]; ring]

theorem evalWithAnswerFn_bgsLeafOneM_spec (h : Hash) (pos layer owner leaf : Nat)
    (rNext : Option (List Node)) (targetLeaf : Option Nat) (cw : Option BgsDigits)
    (hcw : validBgsCw cw) (sd : Node) :
    let res := evalWithAnswerFn h (bgsLeafOneM pos layer owner leaf rNext targetLeaf cw sd)
    res.1 = (evalWithAnswerFn h (bgsLeafOneM pos layer owner leaf rNext none none sd)).1 ∧
    (∀ tl d, targetLeaf = some tl → cw = some d → tl = leaf →
      ∃ mid, res.2 = some mid ∧
        evalWithAnswerFn h (bgsGuardChainM pos layer owner BGS_L leaf
          (bgsCap BGS_L - (d ⟨6, by decide⟩).val) (d ⟨6, by decide⟩).val mid) =
          evalWithAnswerFn h (bgsGuardChainM pos layer owner BGS_L leaf 0 (bgsCap BGS_L) sd)) := by
  have hsvLe : ∀ v, (match targetLeaf, cw with
      | some tl, some d => if tl = leaf then some (d ⟨6, by decide⟩).val else none
      | _, _ => none) = some v → v ≤ bgsCap BGS_L := by
    intro v hv
    cases targetLeaf <;> cases cw <;> simp at hv
    rcases hv with ⟨_, rfl⟩; exact hcw ⟨6, by decide⟩
  have hg := evalWithAnswerFn_bgsGuardWithSave h pos layer owner BGS_L leaf (bgsCap BGS_L) _ sd hsvLe
  have hgNone := (evalWithAnswerFn_bgsGuardWithSave h pos layer owner BGS_L leaf (bgsCap BGS_L)
    none sd (by intro _ h'; cases h')).1
  unfold bgsLeafOneM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  refine ⟨by rw [hg.1, hgNone], fun tl d htl hcwEq hlf => ?_⟩
  subst htl hcwEq hlf
  obtain ⟨mid, hmid1, hmid2⟩ := hg.2 (d ⟨6, by decide⟩).val (by simp)
  exact ⟨mid, hmid1, hmid2.trans hg.1⟩

/-- Helper lemma: `bgsMergeEdgeM` root is independent of `(targetLeaf, cw)` and matches 1 step of
    `bgsVerifyOwnerClimbM`. -/
private theorem evalWithAnswerFn_bgsMergeEdgeM_spec (h : Hash) (pos layer owner height base : Nat)
    (hh : height < BGS_L) (targetLeaf : Option Nat) (cw : Option BgsDigits) (hcw : validBgsCw cw)
    (left right : Node) (svL svR : List Node) :
    let res := evalWithAnswerFn h (bgsMergeEdgeM pos layer owner height base targetLeaf cw left right svL svR)
    res.1 = (evalWithAnswerFn h (bgsMergeEdgeM pos layer owner height base none none left right [] [])).1 ∧
    (∀ tl d, targetLeaf = some tl → cw = some d → tl / 2 ^ (height + 1) = base →
      res.2.length = (if tl / 2 ^ height = 2 * base then svL.length else svR.length) + 1 ∧
      (∀ i < (if tl / 2 ^ height = 2 * base then svL.length else svR.length),
        res.2.getD (i + 1) 0 = (if tl / 2 ^ height = 2 * base then svL else svR).getD i 0) ∧
      ∀ sigLayer : List Node, sigLayer.getD (BGS_L - 1 - height) 0 = res.2.getD 0 0 →
        evalWithAnswerFn h (bgsVerifyOwnerClimbM pos layer owner d sigLayer 1 height (tl / 2 ^ height)
          (if tl / 2 ^ height = 2 * base then left else right)) = res.1) := by
  have hj7 : BGS_L - 1 - height < 7 := by unfold BGS_L at hh ⊢; omega
  have hsaveL_le : ∀ v, (match targetLeaf, cw with
      | some tl, some d =>
          if hj : BGS_L - 1 - height < 7 then
            if tl / 2 ^ height = 2 * base + 1 then some (d ⟨BGS_L - 1 - height, hj⟩).val else none
          else none
      | _, _ => none) = some v → v ≤ bgsCap (BGS_L - 1 - height) := by
    intro v hv
    cases targetLeaf <;> cases cw <;> simp at hv
    rcases hv with ⟨_, hj, rfl⟩; exact hcw ⟨BGS_L - 1 - height, hj⟩
  have hsaveR_le : ∀ v, (match targetLeaf, cw with
      | some tl, some d =>
          if hj : BGS_L - 1 - height < 7 then
            if tl / 2 ^ height = 2 * base then some (d ⟨BGS_L - 1 - height, hj⟩).val else none
          else none
      | _, _ => none) = some v → v ≤ bgsCap (BGS_L - 1 - height) := by
    intro v hv
    cases targetLeaf <;> cases cw <;> simp at hv
    rcases hv with ⟨_, hj, rfl⟩; exact hcw ⟨BGS_L - 1 - height, hj⟩
  have hgL := evalWithAnswerFn_bgsGuardWithSave h pos layer owner (BGS_L - 1 - height) (2 * base)
    (bgsCap (BGS_L - 1 - height)) _ left hsaveL_le
  have hgR := evalWithAnswerFn_bgsGuardWithSave h pos layer owner (BGS_L - 1 - height) (2 * base + 1)
    (bgsCap (BGS_L - 1 - height)) _ right hsaveR_le
  have hgL0 := (evalWithAnswerFn_bgsGuardWithSave h pos layer owner (BGS_L - 1 - height) (2 * base)
    (bgsCap (BGS_L - 1 - height)) none left (by intro _ h'; cases h')).1
  have hgR0 := (evalWithAnswerFn_bgsGuardWithSave h pos layer owner (BGS_L - 1 - height) (2 * base + 1)
    (bgsCap (BGS_L - 1 - height)) none right (by intro _ h'; cases h')).1
  have hrootEq : (evalWithAnswerFn h (bgsMergeEdgeM pos layer owner height base targetLeaf cw left right svL svR)).1 =
      ansNode (h (wireBgsNode pos 0 layer owner (BGS_L - 1 - height) base
        (evalWithAnswerFn h (bgsGuardChainM pos layer owner (BGS_L - 1 - height) (2 * base) 0 (bgsCap (BGS_L - 1 - height)) left))
        (evalWithAnswerFn h (bgsGuardChainM pos layer owner (BGS_L - 1 - height) (2 * base + 1) 0 (bgsCap (BGS_L - 1 - height)) right)))) := by
    unfold bgsMergeEdgeM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have hf : ∀ (root : Node) (s1 s2 : List Node), (evalWithAnswerFn h (match targetLeaf with
        | none => pure (root, [])
        | some tl =>
            if tl / 2 ^ height = 2 * base then pure (root, s1)
            else if tl / 2 ^ height = 2 * base + 1 then pure (root, s2)
            else pure (root, []))).1 = root := by
      intro root _ _; cases targetLeaf with | none => rfl | some _ => dsimp only; split_ifs <;> rfl
    rw [hf, hgL.1, hgR.1]
  have hrootNone : (evalWithAnswerFn h (bgsMergeEdgeM pos layer owner height base none none left right [] [])).1 =
      ansNode (h (wireBgsNode pos 0 layer owner (BGS_L - 1 - height) base
        (evalWithAnswerFn h (bgsGuardChainM pos layer owner (BGS_L - 1 - height) (2 * base) 0 (bgsCap (BGS_L - 1 - height)) left))
        (evalWithAnswerFn h (bgsGuardChainM pos layer owner (BGS_L - 1 - height) (2 * base + 1) 0 (bgsCap (BGS_L - 1 - height)) right)))) := by
    unfold bgsMergeEdgeM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
    rw [hgL0, hgR0]
  refine ⟨hrootEq.trans hrootNone.symm, fun tl d htl hcwEq hdiv => ?_⟩
  subst htl hcwEq
  have hcases : tl / 2 ^ height = 2 * base ∨ tl / 2 ^ height = 2 * base + 1 := by
    have : tl / 2 ^ (height + 1) = (tl / 2 ^ height) / 2 := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
    omega
  rcases hcases with heven | hodd
  · obtain ⟨midR, hmidR1, hmidR2⟩ := hgR.2 (d ⟨BGS_L - 1 - height, hj7⟩).val (by simp [hj7, heven])
    have hsvEq : (evalWithAnswerFn h (bgsMergeEdgeM pos layer owner height base (some tl) (some d) left right svL svR)).2 =
        midR :: svL := by
      unfold bgsMergeEdgeM
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      rw [if_pos heven]
      simp only [evalWithAnswerFn_pure]
      rw [hmidR1]
    refine ⟨by simp [heven, hsvEq], fun i hi => by simp [heven, hsvEq], fun sigLayer hsig => ?_⟩
    rw [hrootEq]
    unfold bgsVerifyOwnerClimbM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, bgsVerifyOwnerClimbM, evalWithAnswerFn_pure]
    rw [hsig, hsvEq, List.getD_cons_zero, heven, two_mul_xor_one,
      show (2 * base) / 2 = base by omega, show (2 * base) % 2 = 0 by omega,
      dif_pos hj7, if_pos rfl, if_pos rfl, if_pos rfl]
    rw [hmidR2, hgR.1]
  · have hne : tl / 2 ^ height ≠ 2 * base := by omega
    obtain ⟨midL, hmidL1, hmidL2⟩ := hgL.2 (d ⟨BGS_L - 1 - height, hj7⟩).val (by simp [hj7, hodd])
    have hsvEq : (evalWithAnswerFn h (bgsMergeEdgeM pos layer owner height base (some tl) (some d) left right svL svR)).2 =
        midL :: svR := by
      unfold bgsMergeEdgeM
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      rw [if_neg hne, if_pos hodd]
      simp only [evalWithAnswerFn_pure]
      rw [hmidL1]
    refine ⟨by simp [hne, hsvEq], fun i hi => by simp [hne, hsvEq], fun sigLayer hsig => ?_⟩
    rw [hrootEq]
    unfold bgsVerifyOwnerClimbM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, bgsVerifyOwnerClimbM, evalWithAnswerFn_pure]
    rw [hsig, hsvEq, List.getD_cons_zero, hodd, two_mul_add_one_xor_one,
      show (2 * base + 1) / 2 = base by omega, dif_pos hj7,
      if_neg (show (2 * base + 1) % 2 ≠ 0 by omega),
      if_neg (show (2 * base + 1) % 2 ≠ 0 by omega),
      if_neg (show 2 * base + 1 ≠ 2 * base by omega)]
    rw [hmidL2, hgL.1]

theorem evalWithAnswerFn_bgsOwnerSubtreeM_spec (h : Hash) (skSeed : BitVec 128)
    (pos layer owner : Nat) (rNext : Option (List Node))
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (hcw : validBgsCw cw) :
    ∀ k base, k < BGS_L →
      let res := evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw k base)
      res.1 = (evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos layer owner rNext none none k base)).1 ∧
      (∀ tl d, targetLeaf = some tl → cw = some d → tl / 2 ^ (k + 1) = base →
        res.2.length = k + 2 ∧
        ∀ sigLayer : List Node,
          (∀ i < k + 2, sigLayer.getD (BGS_L - 1 - k + i) 0 = res.2.getD i 0) →
          let leafNd := (evalWithAnswerFn h (bgsLeafOneM pos layer owner tl rNext none none
            (let prf := h (wireBgsPrf pos 0 layer owner (tl / 2) skSeed)
             if tl % 2 = 0 then seedNode (prf.extractLsb' 0 128) else seedNode (prf.extractLsb' 128 128)))).1
          evalWithAnswerFn h (bgsVerifyOwnerClimbM pos layer owner d sigLayer (k + 1) 0 tl leafNd) = res.1) := by
  intro k
  induction k with
  | zero =>
    intro base _
    unfold bgsOwnerSubtreeM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    set prf := h (wireBgsPrf pos 0 layer owner base skSeed)
    set s0 := seedNode (prf.extractLsb' 0 128)
    set s1 := seedNode (prf.extractLsb' 128 128)
    have hlSpec := evalWithAnswerFn_bgsLeafOneM_spec h pos layer owner (2 * base) rNext targetLeaf cw hcw s0
    have hrSpec := evalWithAnswerFn_bgsLeafOneM_spec h pos layer owner (2 * base + 1) rNext targetLeaf cw hcw s1
    set lRes := evalWithAnswerFn h (bgsLeafOneM pos layer owner (2 * base) rNext targetLeaf cw s0)
    set rRes := evalWithAnswerFn h (bgsLeafOneM pos layer owner (2 * base + 1) rNext targetLeaf cw s1)
    set svL := match lRes.2 with | some m => [m] | none => []
    set svR := match rRes.2 with | some m => [m] | none => []
    have hm := evalWithAnswerFn_bgsMergeEdgeM_spec h pos layer owner 0 base (by decide) targetLeaf cw hcw
      lRes.1 rRes.1 svL svR
    refine ⟨?_, fun tl d htl hcwEq hdiv => ?_⟩
    · rw [hm.1]
      dsimp only [lRes, rRes]
      rw [hlSpec.1, hrSpec.1]
      exact (evalWithAnswerFn_bgsMergeEdgeM_spec h pos layer owner 0 base (by decide) none none trivial _ _ _ _).1.symm
    · obtain ⟨hlen, htail, hver⟩ := hm.2 tl d htl hcwEq hdiv
      have hcases : tl = 2 * base ∨ tl = 2 * base + 1 := by simp at hdiv; omega
      have hsvLen : (if tl / 2 ^ 0 = 2 * base then svL.length else svR.length) = 1 := by
        rcases hcases with rfl | rfl
        · obtain ⟨mid, hmid, _⟩ := hlSpec.2 (2 * base) d htl hcwEq rfl
          simp [svL, hmid]
        · obtain ⟨mid, hmid, _⟩ := hrSpec.2 (2 * base + 1) d htl hcwEq rfl
          simp [svR, hmid]
      refine ⟨by rw [hlen, hsvLen], fun sigLayer hsig => ?_⟩
      have hsig0 : sigLayer.getD (BGS_L - 1 - 0) 0 =
          (evalWithAnswerFn h (bgsMergeEdgeM pos layer owner 0 base targetLeaf cw lRes.1 rRes.1 svL svR)).2.getD 0 0 := by
        simpa using hsig 0 (by decide)
      have hver1 := hver sigLayer hsig0
      rcases hcases with rfl | rfl
      · simp only [pow_zero, Nat.div_one, ↓reduceIte] at hver1
        have hdiv2 : 2 * base / 2 = base := by omega
        have hmod2 : 2 * base % 2 = 0 := by omega
        rw [hdiv2, hmod2, if_pos rfl, ← hlSpec.1]; exact hver1
      · simp only [pow_zero, Nat.div_one, show 2 * base + 1 ≠ 2 * base by omega, ↓reduceIte] at hver1
        have hdiv2 : (2 * base + 1) / 2 = base := by omega
        have hmod2 : (2 * base + 1) % 2 ≠ 0 := by omega
        rw [hdiv2, if_neg hmod2, ← hrSpec.1]; exact hver1
  | succ k ih =>
    intro base hk
    unfold bgsOwnerSubtreeM
    simp only [evalWithAnswerFn_bind]
    have hL := ih (2 * base) (by omega)
    have hR := ih (2 * base + 1) (by omega)
    set lRes := evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw k (2 * base))
    set rRes := evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw k (2 * base + 1))
    have hm := evalWithAnswerFn_bgsMergeEdgeM_spec h pos layer owner (k + 1) base hk targetLeaf cw hcw
      lRes.1 rRes.1 lRes.2 rRes.2
    refine ⟨?_, fun tl d htl hcwEq hdiv => ?_⟩
    · rw [hm.1]
      dsimp only [lRes, rRes]
      rw [hL.1, hR.1]
      exact (evalWithAnswerFn_bgsMergeEdgeM_spec h pos layer owner (k + 1) base hk none none trivial _ _ _ _).1.symm
    · obtain ⟨hlenM, htailM, hverM⟩ := hm.2 tl d htl hcwEq hdiv
      have hcases : tl / 2 ^ (k + 1) = 2 * base ∨ tl / 2 ^ (k + 1) = 2 * base + 1 := by
        have h1 : tl / 2 ^ (k + 1 + 1) = (tl / 2 ^ (k + 1)) / 2 := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
        rw [hdiv] at h1; omega
      rcases hcases with heven | hodd
      · obtain ⟨hlenL, hverL⟩ := hL.2 tl d htl hcwEq heven
        refine ⟨by rw [hlenM, if_pos heven, hlenL], fun sigLayer hsig => ?_⟩
        rw [show k + 1 + 1 = (k + 1) + 1 by omega,
          evalWithAnswerFn_bgsVerifyOwnerClimbM_add h pos layer owner d sigLayer (k + 1) 1 0 tl _]
        simp only [Nat.zero_add]
        have hsigL : ∀ i < k + 2, sigLayer.getD (BGS_L - 1 - k + i) 0 = lRes.2.getD i 0 := by
          intro i hi
          have h1 := hsig (i + 1) (by omega)
          have h2 := htailM i (by rw [if_pos heven, hlenL]; exact hi)
          rw [if_pos heven] at h2
          rw [show BGS_L - 1 - k + i = BGS_L - 1 - (k + 1) + (i + 1) by omega, h1, h2]
        rw [hverL sigLayer hsigL]
        have hsig0 : sigLayer.getD (BGS_L - 1 - (k + 1)) 0 =
            (evalWithAnswerFn h (bgsMergeEdgeM pos layer owner (k + 1) base targetLeaf cw lRes.1 rRes.1 lRes.2 rRes.2)).2.getD 0 0 := by
          simpa using hsig 0 (by omega)
        simpa [heven] using hverM sigLayer hsig0
      · have hne : tl / 2 ^ (k + 1) ≠ 2 * base := by omega
        obtain ⟨hlenR, hverR⟩ := hR.2 tl d htl hcwEq hodd
        refine ⟨by rw [hlenM, if_neg hne, hlenR], fun sigLayer hsig => ?_⟩
        rw [show k + 1 + 1 = (k + 1) + 1 by omega,
          evalWithAnswerFn_bgsVerifyOwnerClimbM_add h pos layer owner d sigLayer (k + 1) 1 0 tl _]
        simp only [Nat.zero_add]
        have hsigR : ∀ i < k + 2, sigLayer.getD (BGS_L - 1 - k + i) 0 = rRes.2.getD i 0 := by
          intro i hi
          have h1 := hsig (i + 1) (by omega)
          have h2 := htailM i (by rw [if_neg hne, hlenR]; exact hi)
          rw [if_neg hne] at h2
          rw [show BGS_L - 1 - k + i = BGS_L - 1 - (k + 1) + (i + 1) by omega, h1, h2]
        rw [hverR sigLayer hsigR]
        have hsig0 : sigLayer.getD (BGS_L - 1 - (k + 1)) 0 =
            (evalWithAnswerFn h (bgsMergeEdgeM pos layer owner (k + 1) base targetLeaf cw lRes.1 rRes.1 lRes.2 rRes.2)).2.getD 0 0 := by
          simpa using hsig 0 (by omega)
        simpa [hne] using hverM sigLayer hsig0

/-- Full BGS owner tree correctness: root is independent of `(targetLeaf, cw)`, saved list has
    length `7`, and `bgsVerifyLayerM` recovers the exact owner root. -/
theorem evalWithAnswerFn_bgsOwnerTreeM_spec (h : Hash) (skSeed : BitVec 128)
    (pos layer owner : Nat) (rNext : Option (List Node))
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (hcw : validBgsCw cw) :
    let res := evalWithAnswerFn h (bgsOwnerTreeM skSeed pos layer owner rNext targetLeaf cw)
    res.1 = (evalWithAnswerFn h (bgsOwnerTreeM skSeed pos layer owner rNext none none)).1 ∧
    (∀ tl d, targetLeaf = some tl → cw = some d → tl < BGS_T →
      res.2.length = 7 ∧
      evalWithAnswerFn h (bgsVerifyLayerM pos layer owner tl d (rNext.map fun rs => rs.getD tl 0) res.2) = res.1) := by
  have hsub := evalWithAnswerFn_bgsOwnerSubtreeM_spec h skSeed pos layer owner rNext targetLeaf cw hcw 5 0 (by decide)
  refine ⟨hsub.1, fun tl d htl hcwEq htlLt => ?_⟩
  have hdiv : tl / 2 ^ 6 = 0 := Nat.div_eq_of_lt (by simpa [BGS_T] using htlLt)
  obtain ⟨hlen, hver⟩ := hsub.2 tl d htl hcwEq hdiv
  refine ⟨hlen, ?_⟩
  have hleafMid : evalWithAnswerFn h (bgsGuardChainM pos layer owner BGS_L tl
      (bgsCap BGS_L - (d ⟨6, by decide⟩).val) (d ⟨6, by decide⟩).val
      ((evalWithAnswerFn h (bgsOwnerTreeM skSeed pos layer owner rNext targetLeaf cw)).2.getD BGS_L 0)) =
      evalWithAnswerFn h (bgsGuardChainM pos layer owner BGS_L tl 0 (bgsCap BGS_L)
        (let prf := h (wireBgsPrf pos 0 layer owner (tl / 2) skSeed)
         if tl % 2 = 0 then seedNode (prf.extractLsb' 0 128) else seedNode (prf.extractLsb' 128 128))) := by
    -- Extract the leaf saved node (index `k + 1` of `bgsOwnerSubtreeM`) by induction on `k`
    have aux : ∀ k base, k < BGS_L → tl / 2 ^ (k + 1) = base →
        (evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos layer owner rNext (some tl) (some d) k base)).2.getD (k + 1) 0 =
        (evalWithAnswerFn h (bgsLeafOneM pos layer owner tl rNext (some tl) (some d)
          (let prf := h (wireBgsPrf pos 0 layer owner (tl / 2) skSeed)
           if tl % 2 = 0 then seedNode (prf.extractLsb' 0 128) else seedNode (prf.extractLsb' 128 128)))).2.getD 0 := by
      intro k
      induction k with
      | zero =>
        intro base _ hbd
        unfold bgsOwnerSubtreeM
        simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
        set prf := h (wireBgsPrf pos 0 layer owner base skSeed)
        set s0 := seedNode (prf.extractLsb' 0 128)
        set s1 := seedNode (prf.extractLsb' 128 128)
        set lRes := evalWithAnswerFn h (bgsLeafOneM pos layer owner (2 * base) rNext (some tl) (some d) s0)
        set rRes := evalWithAnswerFn h (bgsLeafOneM pos layer owner (2 * base + 1) rNext (some tl) (some d) s1)
        set svL := match lRes.2 with | some m => [m] | none => []
        set svR := match rRes.2 with | some m => [m] | none => []
        have hcases : tl = 2 * base ∨ tl = 2 * base + 1 := by simp at hbd; omega
        have hm := evalWithAnswerFn_bgsMergeEdgeM_spec h pos layer owner 0 base (by decide) (some tl) (some d)
          (by simpa [hcwEq] using hcw) lRes.1 rRes.1 svL svR
        obtain ⟨_, htail, _⟩ := hm.2 tl d rfl rfl hbd
        rcases hcases with rfl | rfl
        · have hl := (evalWithAnswerFn_bgsLeafOneM_spec h pos layer owner (2 * base) rNext (some (2 * base)) (some d)
            (by simpa [hcwEq] using hcw) s0).2 (2 * base) d rfl rfl rfl
          obtain ⟨mid, hmid, _⟩ := hl
          have ht0 := htail 0 (by simp [svL, lRes, hmid])
          rw [ht0]
          have hdiv2 : 2 * base / 2 = base := by omega
          have hmod2 : 2 * base % 2 = 0 := by omega
          rw [hdiv2, hmod2]
          simp [svL, lRes, prf, s0, hmid]
        · have hr := (evalWithAnswerFn_bgsLeafOneM_spec h pos layer owner (2 * base + 1) rNext (some (2 * base + 1)) (some d)
            (by simpa [hcwEq] using hcw) s1).2 (2 * base + 1) d rfl rfl rfl
          obtain ⟨mid, hmid, _⟩ := hr
          have ht0 := htail 0 (by simp [svR, rRes, hmid])
          rw [ht0]
          have hdiv2 : (2 * base + 1) / 2 = base := by omega
          have hmod2 : (2 * base + 1) % 2 ≠ 0 := by omega
          rw [hdiv2, if_neg hmod2]
          simp [svR, rRes, prf, s1, hmid]
      | succ k ihk =>
        intro base hk hbd
        unfold bgsOwnerSubtreeM
        simp only [evalWithAnswerFn_bind]
        set lRes := evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos layer owner rNext (some tl) (some d) k (2 * base))
        set rRes := evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos layer owner rNext (some tl) (some d) k (2 * base + 1))
        have hcases : tl / 2 ^ (k + 1) = 2 * base ∨ tl / 2 ^ (k + 1) = 2 * base + 1 := by
          have h1 : tl / 2 ^ (k + 1 + 1) = (tl / 2 ^ (k + 1)) / 2 := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
          rw [hbd] at h1; omega
        have hm := evalWithAnswerFn_bgsMergeEdgeM_spec h pos layer owner (k + 1) base hk (some tl) (some d)
          (by simpa [hcwEq] using hcw) lRes.1 rRes.1 lRes.2 rRes.2
        obtain ⟨_, htail, _⟩ := hm.2 tl d rfl rfl hbd
        rcases hcases with heven | hodd
        · have hlenL := ((evalWithAnswerFn_bgsOwnerSubtreeM_spec h skSeed pos layer owner rNext (some tl) (some d)
            (by simpa [hcwEq] using hcw) k (2 * base) (by omega)).2 tl d rfl rfl heven).1
          have ht := htail (k + 1) (by rw [if_pos heven]; exact lt_of_lt_of_eq (by omega) hlenL.symm)
          rw [if_pos heven] at ht
          exact ht.trans (ihk (2 * base) (by omega) heven)
        · have hne : tl / 2 ^ (k + 1) ≠ 2 * base := by omega
          have hlenR := ((evalWithAnswerFn_bgsOwnerSubtreeM_spec h skSeed pos layer owner rNext (some tl) (some d)
            (by simpa [hcwEq] using hcw) k (2 * base + 1) (by omega)).2 tl d rfl rfl hodd).1
          have ht := htail (k + 1) (by rw [if_neg hne]; exact lt_of_lt_of_eq (by omega) hlenR.symm)
          rw [if_neg hne] at ht
          exact ht.trans (ihk (2 * base + 1) (by omega) hodd)
    subst htl hcwEq
    rw [bgsOwnerTreeM, BGS_L, aux 5 0 (by decide) hdiv]
    obtain ⟨mid, hmid1, hmid2⟩ := (evalWithAnswerFn_bgsLeafOneM_spec h pos layer owner tl rNext (some tl) (some d)
      hcw _).2 tl d rfl rfl rfl
    rw [hmid1]; exact hmid2
  unfold bgsVerifyLayerM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  rw [hleafMid]
  have hleafEq : ansNode (h (wireBgsLeaf pos 0 layer owner tl
      (evalWithAnswerFn h (bgsGuardChainM pos layer owner BGS_L tl 0 (bgsCap BGS_L)
        (let prf := h (wireBgsPrf pos 0 layer owner (tl / 2) skSeed)
         if tl % 2 = 0 then seedNode (prf.extractLsb' 0 128) else seedNode (prf.extractLsb' 128 128))))
      (rNext.map fun rs => rs.getD tl 0))) =
      (evalWithAnswerFn h (bgsLeafOneM pos layer owner tl rNext none none
        (let prf := h (wireBgsPrf pos 0 layer owner (tl / 2) skSeed)
         if tl % 2 = 0 then seedNode (prf.extractLsb' 0 128) else seedNode (prf.extractLsb' 128 128)))).1 := by
    simp only [bgsLeafOneM, bgsGuardWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  rw [hleafEq]
  exact hver _ (fun i _ => by simp only [BGS_L, Nat.reduceSub, Nat.zero_add]; rfl)

private theorem evalWithAnswerFn_bgsMerklePairM_getD (h : Hash) (pos height : Nat) :
    ∀ idx cur acc i, i < cur.length / 2 →
      (evalWithAnswerFn h (bgsMerklePairM pos height idx cur acc)).getD (acc.length + i) 0 =
        nz (bgsMerkleNarrow (height + 1))
          (ansNode (h (wireBgsMerkle pos 0 height (idx + i) (cur.getD (2 * i) 0) (cur.getD (2 * i + 1) 0)))) := by
  intro idx cur
  induction cur using List.twoStepInduction generalizing idx with
  | nil => intro _ _ hi; simp at hi
  | singleton a => intro _ _ hi; simp at hi
  | cons_cons a b rest ih =>
    intro acc i hi
    unfold bgsMerklePairM
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    cases i with
    | zero =>
      -- Element at index `acc.length` is the newly pushed head of `acc`, preserved by `bgsMerklePairM`
      have hpres : ∀ (idx' : Nat) (ys acc' : List Node) (k : Nat), k < acc'.length →
          (evalWithAnswerFn h (bgsMerklePairM pos height idx' ys acc')).getD k 0 =
            acc'.reverse.getD k 0 := by
        intro idx' ys
        induction ys using List.twoStepInduction generalizing idx' with
        | nil => intro _ _ _; simp [bgsMerklePairM]
        | singleton _ => intro _ _ _; simp [bgsMerklePairM]
        | cons_cons x y zs ihy =>
          intro acc' k hk
          unfold bgsMerklePairM
          rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, ihy (idx' + 1) _ k (by simp; omega)]
          rw [List.reverse_cons, getD_append_left _ _ _ _ (by simp; omega)]
      simp only [Nat.add_zero]
      rw [hpres (idx + 1) rest _ acc.length (by simp)]
      rw [List.reverse_cons, getD_append_right _ _ _ _ (by simp)]
      simp only [List.length_reverse, Nat.sub_self, List.getD_cons_zero, Nat.mul_zero]
      rfl
    | succ i' =>
      have h1 := ih (idx + 1) (nz (bgsMerkleNarrow (height + 1)) (ansNode (h (wireBgsMerkle pos 0 height idx a b))) :: acc) i' (by simp at hi; omega)
      simp only [List.length_cons] at h1
      rw [show acc.length + (i' + 1) = acc.length + 1 + i' by omega, h1]
      rw [show idx + 1 + i' = idx + (i' + 1) by omega,
        show 2 * (i' + 1) = 2 * i' + 1 + 1 by omega]
      rfl

theorem nz_zero (b : Bool) : nz b 0 = 0 := by cases b <;> decide

private theorem bgsMerklePairM_nz (h : Hash) (pos height : Nat) (cur : List Node) (hlen : cur.length % 2 = 0)
    (i : Nat) :
    nz (bgsMerkleNarrow (height + 1)) ((evalWithAnswerFn h (bgsMerklePairM pos height 0 cur [])).getD i 0) =
      (evalWithAnswerFn h (bgsMerklePairM pos height 0 cur [])).getD i 0 := by
  by_cases hi : i < cur.length / 2
  · have hp := evalWithAnswerFn_bgsMerklePairM_getD h pos height 0 cur [] i hi
    simp only [List.length_nil, Nat.zero_add] at hp
    rw [hp, nz_nz]
  · have hl : (evalWithAnswerFn h (bgsMerklePairM pos height 0 cur [])).length ≤ i := by
      rw [length_bgsMerklePairM]; simp; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl, Option.getD_none, nz_zero]

theorem evalWithAnswerFn_bgsMerkleReduceM_spec (h : Hash) (pos : Nat) :
    ∀ rem height idx cur auth, cur.length = 2 ^ rem → idx < 2 ^ rem →
      (∀ i, nz (bgsMerkleNarrow height) (cur.getD i 0) = cur.getD i 0) →
      let res := evalWithAnswerFn h (bgsMerkleReduceM pos rem height idx cur auth)
      res.1 = (evalWithAnswerFn h (bgsMerkleReduceM pos rem height 0 cur [])).1 ∧
      res.2.length = auth.length + rem ∧
      (∀ i < auth.length, res.2.getD i 0 = auth.reverse.getD i 0) ∧
      evalWithAnswerFn h (bgsVerifyMerkleM pos height idx (res.2.drop auth.length) (cur.getD idx 0)) = res.1 := by
  intro rem
  induction rem with
  | zero =>
    intro height idx cur auth hlen hidx _
    have hidx0 : idx = 0 := by omega
    subst hidx0
    unfold bgsMerkleReduceM
    simp only [evalWithAnswerFn_pure]
    have hdrop : auth.reverse.drop auth.length = [] := by
      rw [List.drop_eq_nil_iff, List.length_reverse]
    refine ⟨trivial, by simp, fun _ _ => trivial, ?_⟩
    rw [hdrop]; simp [bgsVerifyMerkleM]
    cases cur with | nil => simp at hlen | cons x xs => rfl
  | succ rem ih =>
    intro height idx cur auth hlen hidx hcur
    unfold bgsMerkleReduceM
    simp only [evalWithAnswerFn_bind]
    have hnxtFix := bgsMerklePairM_nz h pos height cur (by rw [hlen, pow_succ]; omega)
    set nxt := evalWithAnswerFn h (bgsMerklePairM pos height 0 cur [])
    have hnxtLen : nxt.length = 2 ^ rem := by
      rw [length_bgsMerklePairM, List.length_nil, Nat.zero_add, hlen, pow_succ]; omega
    have hidx2 : idx / 2 < 2 ^ rem := by rw [pow_succ] at hidx; omega
    have hih := ih (height + 1) (idx / 2) nxt (cur.getD (idx ^^^ 1) 0 :: auth) hnxtLen hidx2 hnxtFix
    have hih0 := (ih (height + 1) 0 nxt [cur.getD (0 ^^^ 1) 0] hnxtLen (by positivity) hnxtFix).1
    have hlenRes : (evalWithAnswerFn h (bgsMerkleReduceM pos rem (height + 1) (idx / 2) nxt (cur.getD (idx ^^^ 1) 0 :: auth))).2.length =
        auth.length + (rem + 1) := by
      have hlen2 := hih.2.1; simp only [List.length_cons] at hlen2; omega
    refine ⟨hih.1.trans hih0.symm, hlenRes, fun i hi => ?_, ?_⟩
    · rw [hih.2.2.1 i (by simp; omega), List.reverse_cons, getD_append_left _ _ _ _ (by simp; omega)]
    · set res := evalWithAnswerFn h (bgsMerkleReduceM pos rem (height + 1) (idx / 2) nxt (cur.getD (idx ^^^ 1) 0 :: auth))
      have hhead : res.2.drop auth.length = cur.getD (idx ^^^ 1) 0 :: res.2.drop (auth.length + 1) := by
        have hlt : auth.length < res.2.length := by rw [hih.2.1]; simp; omega
        rw [List.drop_eq_getElem_cons hlt]
        congr 1
        have hget := hih.2.2.1 auth.length (by simp)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at hget
        simpa [List.reverse_cons, getD_append_right] using hget
      rw [hhead]
      unfold bgsVerifyMerkleM
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, hcur]
      have hnodeEq : nz (bgsMerkleNarrow (height + 1)) (ansNode (h (wireBgsMerkle pos 0 height (idx / 2)
          (if idx % 2 = 0 then cur.getD idx 0 else cur.getD (idx ^^^ 1) 0)
          (if idx % 2 = 0 then cur.getD (idx ^^^ 1) 0 else cur.getD idx 0)))) = nxt.getD (idx / 2) 0 := by
        have hpair := evalWithAnswerFn_bgsMerklePairM_getD h pos height 0 cur [] (idx / 2)
          (by rw [hlen, pow_succ]; omega)
        simp only [List.length_nil, Nat.zero_add] at hpair
        rw [hpair, Nat.zero_add]
        by_cases hev : idx % 2 = 0
        · have h1 : 2 * (idx / 2) = idx := by omega
          have h2 : idx ^^^ 1 = 2 * (idx / 2) + 1 := by
            calc idx ^^^ 1 = (2 * (idx / 2)) ^^^ 1 := by rw [h1]
              _ = 2 * (idx / 2) + 1 := two_mul_xor_one _
          rw [if_pos hev, if_pos hev, h2, h1]
        · have h2 : 2 * (idx / 2) + 1 = idx := by omega
          have h1 : idx ^^^ 1 = 2 * (idx / 2) := by
            calc idx ^^^ 1 = (2 * (idx / 2) + 1) ^^^ 1 := by rw [h2]
              _ = 2 * (idx / 2) := two_mul_add_one_xor_one _
          rw [if_neg hev, if_neg hev, h1, h2]
      rw [hnodeEq]
      simpa using hih.2.2.2

/-- Canonical BGS owner roots of layer `layer` (depends only on `skSeed, pos` and tags `0, 1`). -/
def canonBgsLayerRoots (h : Hash) (skSeed : BitVec 128) (pos : Nat) : Nat → List Node
  | 0 => (List.range BGS_T).map fun owner =>
      (evalWithAnswerFn h (bgsOwnerTreeM skSeed pos 7 owner none none none)).1
  | k + 1 =>
      let prev := canonBgsLayerRoots h skSeed pos k
      (List.range BGS_T).map fun owner =>
        (evalWithAnswerFn h (bgsOwnerTreeM skSeed pos (7 - (k + 1)) owner (some prev) none none)).1

/-- Canonical BGS forest root at global position `pos` (depends only on `skSeed, pos` and tags `0, 1`). -/
def canonForestRoot (h : Hash) (skSeed : BitVec 128) (pos : Nat) : Node :=
  (evalWithAnswerFn h (bgsMerkleReduceM pos BGS_U 0 0 (canonBgsLayerRoots h skSeed pos 7) [])).1

theorem evalWithAnswerFn_bgsSignFtsM_spec (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    let res := evalWithAnswerFn h (bgsSignFtsM skSeed gd)
    res.1 = canonForestRoot h skSeed gd.pos.toNat ∧
    res.2.length = FTS_NODES ∧
    ∀ nodes : Fin TOTAL_NODES → Node,
      (∀ k : Fin TOTAL_NODES, k.val < FTS_NODES → nodes k = res.2.getD k.val 0) →
      evalWithAnswerFn h (bgsVerifyFtsM gd nodes) = res.1 := by
  have hbuild : ∀ (layer : Nat) (rNext : Option (List Node)) (openOwner targetLeaf : Nat)
      (cw : BgsDigits) (hcw : validBgsCw (some cw)) (ho : openOwner < BGS_T) (htl : targetLeaf < BGS_T),
      let res := evalWithAnswerFn h (bgsBuildLayerOwnersM skSeed gd.pos.toNat layer rNext openOwner targetLeaf cw BGS_T [] [])
      res.1 = (List.range BGS_T).map (fun owner =>
        (evalWithAnswerFn h (bgsOwnerTreeM skSeed gd.pos.toNat layer owner rNext none none)).1) ∧
      res.2.length = 7 ∧
      evalWithAnswerFn h (bgsVerifyLayerM gd.pos.toNat layer openOwner targetLeaf cw
        (rNext.map fun rs => rs.getD targetLeaf 0) res.2) = res.1.getD openOwner 0 := by
    intro layer rNext openOwner targetLeaf cw hcw ho htl
    have hinv : ∀ rem roots saved, rem ≤ BGS_T →
        roots.length = BGS_T - rem →
        (∀ i < roots.length, roots.reverse.getD i 0 =
          (evalWithAnswerFn h (bgsOwnerTreeM skSeed gd.pos.toNat layer i rNext none none)).1) →
        (openOwner < BGS_T - rem → saved.length = 7 ∧
          evalWithAnswerFn h (bgsVerifyLayerM gd.pos.toNat layer openOwner targetLeaf cw
            (rNext.map fun rs => rs.getD targetLeaf 0) saved) =
            (evalWithAnswerFn h (bgsOwnerTreeM skSeed gd.pos.toNat layer openOwner rNext none none)).1) →
        let res := evalWithAnswerFn h (bgsBuildLayerOwnersM skSeed gd.pos.toNat layer rNext openOwner targetLeaf cw rem roots saved)
        res.1 = (List.range BGS_T).map (fun owner =>
          (evalWithAnswerFn h (bgsOwnerTreeM skSeed gd.pos.toNat layer owner rNext none none)).1) ∧
        res.2.length = 7 ∧
        evalWithAnswerFn h (bgsVerifyLayerM gd.pos.toNat layer openOwner targetLeaf cw
          (rNext.map fun rs => rs.getD targetLeaf 0) res.2) =
          (evalWithAnswerFn h (bgsOwnerTreeM skSeed gd.pos.toNat layer openOwner rNext none none)).1 := by
      intro rem
      induction rem with
      | zero =>
        intro roots saved _ hlen hroots hsaved
        simp only [bgsBuildLayerOwnersM, evalWithAnswerFn_pure, Nat.sub_zero] at hlen hsaved ⊢
        refine ⟨?_, (hsaved ho).1, (hsaved ho).2⟩
        apply List.ext_getElem
        · simp [hlen]
        · intro i hi1 hi2
          have hilt : i < roots.length := by simpa using hi1
          have hg := hroots i hilt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1] at hg
          simpa using hg
      | succ rem ih =>
        intro roots saved hrem hlen hroots hsaved
        unfold bgsBuildLayerOwnersM
        simp only [evalWithAnswerFn_bind]
        set own := BGS_T - (rem + 1)
        have hspec := evalWithAnswerFn_bgsOwnerTreeM_spec h skSeed gd.pos.toNat layer own rNext
          (if own = openOwner then some targetLeaf else none)
          (if own = openOwner then some cw else none)
          (by split_ifs; exact hcw; trivial)
        apply ih _ _ (by omega) (by simp [hlen]; omega)
        · intro i hi
          rw [List.reverse_cons]
          by_cases hlt : i < roots.length
          · rw [getD_append_left _ _ _ _ (by simpa using hlt)]
            exact hroots i hlt
          · have hiEq : i = own := by simp only [List.length_cons] at hi; omega
            rw [getD_append_right _ _ _ _ (by simp; omega)]
            have hsub0 : i - roots.reverse.length = 0 := by simp [hlen, own]; omega
            rw [hsub0, List.getD_cons_zero, hiEq, hspec.1]
        · intro hlt
          by_cases heq : own = openOwner
          · simp only [heq, ↓reduceIte]
            have hspec' := evalWithAnswerFn_bgsOwnerTreeM_spec h skSeed gd.pos.toNat layer openOwner rNext
              (some targetLeaf) (some cw) hcw
            obtain ⟨hl7, hv⟩ := hspec'.2 targetLeaf cw rfl rfl htl
            exact ⟨hl7, hv.trans hspec'.1⟩
          · simp only [heq, ↓reduceIte]
            exact hsaved (by omega)
    have h0 := hinv BGS_T [] [] le_rfl (by simp) (by intro _ hi; simp at hi) (by intro h'; omega)
    refine ⟨h0.1, h0.2.1, ?_⟩
    rw [h0.1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact ho)]
    simpa using h0.2.2
  -- Induction over the 8 BGS layers `rem = 8` down to `0`
  have hlayers : ∀ rem rNext accSig, rem ≤ BGS_R →
      accSig.length = (BGS_R - rem) * 7 →
      (rem = BGS_R → rNext = none) →
      (∀ (hremLt : rem < BGS_R), rNext = some (canonBgsLayerRoots h skSeed gd.pos.toNat (BGS_R - 1 - rem))) →
      let res := evalWithAnswerFn h (bgsSignLayersM skSeed gd rem rNext accSig)
      res.1 = canonBgsLayerRoots h skSeed gd.pos.toNat 7 ∧
      res.2.length = 56 ∧
      (∀ i < accSig.length, res.2.getD i 0 = accSig.getD i 0) ∧
      (∀ (nodes : Fin TOTAL_NODES → Node) (childOpt : Option Node),
        (∀ k : Fin TOTAL_NODES, k.val < 56 → nodes k = res.2.getD k.val 0) →
        (rem = BGS_R → childOpt = none) →
        (∀ (hremLt : rem < BGS_R),
          childOpt = some ((canonBgsLayerRoots h skSeed gd.pos.toNat (BGS_R - 1 - rem)).getD
            (if h0 : rem = 0 then gd.uIdx.val else (gd.leaves ⟨rem - 1, by omega⟩).val) 0)) →
        evalWithAnswerFn h (bgsVerifyLayersM gd nodes rem childOpt) =
          (canonBgsLayerRoots h skSeed gd.pos.toNat 7).getD gd.uIdx.val 0) := by
    intro rem
    induction rem with
    | zero =>
      intro rNext accSig _ hlen _ hrSome
      have h7 : BGS_R - 1 - 0 = 7 := by decide
      have hr7 := hrSome (by decide)
      rw [h7] at hr7
      unfold bgsSignLayersM
      simp only [evalWithAnswerFn_pure, hr7, Option.getD_some]
      refine ⟨trivial, by simpa [BGS_R] using hlen, fun _ _ => trivial, fun nodes childOpt _ _ hch => ?_⟩
      have hch0 := hch (by decide)
      rw [h7] at hch0
      simp only [↓reduceDIte] at hch0
      simp only [bgsVerifyLayersM, evalWithAnswerFn_pure, hch0, Option.getD_some]
    | succ rem ih =>
      intro rNext accSig hrem hlen hrTop hrSome
      unfold bgsSignLayersM
      dsimp only
      have hsLt : rem < BGS_R := by omega
      set openOwner :=
        if hs : rem = 0 then gd.uIdx.val
        else if hsLt' : rem - 1 < BGS_R then (gd.leaves ⟨rem - 1, hsLt'⟩).val
        else 0
      set targetLeaf := (gd.leaves ⟨rem, hsLt⟩).val
      set cw := bgsUnrank (gd.ranks ⟨rem, hsLt⟩)
      have hoLt : openOwner < BGS_T := by
        dsimp only [openOwner]
        split_ifs with h1 h2
        · simpa [BGS_O, BGS_T] using gd.uIdx.isLt
        · exact (gd.leaves ⟨rem - 1, h2⟩).isLt
        · decide
      have htlLt : targetLeaf < BGS_T := (gd.leaves ⟨rem, hsLt⟩).isLt
      simp only [hsLt, ↓reduceDIte]
      rw [evalWithAnswerFn_bind]
      have hb := hbuild rem rNext openOwner targetLeaf cw (validBgsCw_unrank _) hoLt htlLt
      generalize hbEq : evalWithAnswerFn h
        (bgsBuildLayerOwnersM skSeed gd.pos.toNat rem rNext openOwner targetLeaf cw BGS_T [] []) = bRes at hb ⊢
      rcases bRes with ⟨roots, layerSaved⟩
      obtain ⟨hrootsEq, hsavedLen, hverLayer⟩ := hb
      dsimp only at hrootsEq hsavedLen hverLayer
      have hrootsCanon : roots = canonBgsLayerRoots h skSeed gd.pos.toNat (BGS_R - 1 - rem) := by
        rw [hrootsEq]
        by_cases htop : rem + 1 = BGS_R
        · have hrem7 : rem = 7 := by unfold BGS_R at htop; omega
          have hrNone : rNext = none := hrTop htop
          subst hrem7 hrNone
          rfl
        · have hremLt : rem + 1 < BGS_R := by omega
          have hrPrev := hrSome hremLt
          have hsub : BGS_R - 1 - rem = (BGS_R - 1 - (rem + 1)) + 1 := by unfold BGS_R at hrem hremLt ⊢; omega
          have h7sub : 7 - ((BGS_R - 1 - (rem + 1)) + 1) = rem := by unfold BGS_R at hrem hremLt ⊢; omega
          rw [hsub, canonBgsLayerRoots, h7sub, hrPrev]
      have hih := ih (some roots) (accSig ++ layerSaved) (by omega)
        (by rw [List.length_append, hlen, hsavedLen]; omega)
        (by intro hcon; omega)
        (by intro _; rw [hrootsCanon])
      refine ⟨hih.1, hih.2.1, fun i hi => ?_, fun nodes childOpt hnodes hcTop hcSome => ?_⟩
      · rw [hih.2.2.1 i (by rw [List.length_append]; omega), getD_append_left _ _ i 0 hi]
      · unfold bgsVerifyLayersM
        dsimp only
        simp only [hsLt, ↓reduceDIte]
        rw [evalWithAnswerFn_bind]
        have hslice : sliceNodes nodes (bgsLayerSigBase rem) (BGS_L + 1) = layerSaved := by
          apply sliceNodes_eq nodes (bgsLayerSigBase rem) (BGS_L + 1) layerSaved
            (by simpa [BGS_L] using hsavedLen)
            (by unfold bgsLayerSigBase BGS_R BGS_L TOTAL_NODES; omega)
          intro i hi
          have hbase : bgsLayerSigBase rem = accSig.length := by
            rw [hlen]; unfold bgsLayerSigBase BGS_R BGS_L; omega
          have hlt56 : bgsLayerSigBase rem + i < 56 := by
            unfold BGS_L at hi; unfold bgsLayerSigBase BGS_R BGS_L; omega
          have hn := hnodes ⟨bgsLayerSigBase rem + i, by unfold TOTAL_NODES; omega⟩ hlt56
          dsimp only at hn
          rw [hn, hih.2.2.1 (bgsLayerSigBase rem + i) (by rw [List.length_append, hbase, hsavedLen]; unfold BGS_L at hi; omega)]
          rw [getD_append_right accSig layerSaved (bgsLayerSigBase rem + i) 0 (by omega)]
          rw [show bgsLayerSigBase rem + i - accSig.length = i by omega]
        have hchEq : childOpt = rNext.map (fun rs => rs.getD targetLeaf 0) := by
          by_cases htop : rem + 1 = BGS_R
          · rw [hcTop htop, hrTop htop]; rfl
          · have hremLt : rem + 1 < BGS_R := by omega
            rw [hcSome hremLt, hrSome hremLt]
            simp only [Option.map_some, show rem + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel, targetLeaf]
        rw [hslice, hchEq, hverLayer, hrootsCanon]
        apply hih.2.2.2 nodes _ hnodes (by intro hcon; omega)
        intro _
        refine congrArg (fun idx => some ((canonBgsLayerRoots h skSeed gd.pos.toNat (BGS_R - 1 - rem)).getD idx 0)) ?_
        dsimp only [openOwner]
        by_cases h0 : rem = 0
        · simp [h0]
        · have hm1 : rem - 1 < BGS_R := by omega
          simp [h0, hm1]
  unfold bgsSignFtsM bgsVerifyFtsM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  have hL := hlayers BGS_R none [] le_rfl (by simp) (fun _ => rfl) (fun h => by omega)
  set lRes := evalWithAnswerFn h (bgsSignLayersM skSeed gd BGS_R none [])
  have hlen64 : lRes.1.length = 2 ^ BGS_U := by
    have := length_bgsSignLayersM_fst h skSeed gd BGS_R none [] (by decide)
    simpa [BGS_T, BGS_U] using this
  have hM := evalWithAnswerFn_bgsMerkleReduceM_spec h gd.pos.toNat BGS_U 0 gd.uIdx.val lRes.1 [] hlen64
    (by simpa [BGS_U, BGS_O] using gd.uIdx.isLt) (fun _ => rfl)
  set mRes := evalWithAnswerFn h (bgsMerkleReduceM gd.pos.toNat BGS_U 0 gd.uIdx.val lRes.1 [])
  refine ⟨?_, ?_, fun nodes hnodes => ?_⟩
  · unfold canonForestRoot; rw [hM.1, hL.1]
  · rw [List.length_append, hL.2.1, hM.2.1]; decide
  · have hnodes56 : ∀ k : Fin TOTAL_NODES, k.val < 56 → nodes k = lRes.2.getD k.val 0 := by
      intro k hk
      rw [hnodes k (by unfold FTS_NODES; omega)]
      exact getD_append_left lRes.2 mRes.2 k.val 0 (by rw [hL.2.1]; exact hk)
    have hlayersVer := hL.2.2.2 nodes none hnodes56 (fun _ => rfl) (fun h => by omega)
    rw [hlayersVer, ← hL.1]
    have huAuth : sliceNodes nodes BGS_OTREE_SIG_BASE BGS_U = mRes.2 := by
      apply sliceNodes_eq nodes BGS_OTREE_SIG_BASE BGS_U mRes.2 (by simpa using hM.2.1) (by decide)
      intro i hi
      have hn := hnodes ⟨BGS_OTREE_SIG_BASE + i, by unfold BGS_U at hi; unfold BGS_OTREE_SIG_BASE TOTAL_NODES; omega⟩
        (by dsimp only; unfold BGS_U at hi; unfold BGS_OTREE_SIG_BASE FTS_NODES; omega)
      dsimp only at hn
      rw [hn, getD_append_right lRes.2 mRes.2 (BGS_OTREE_SIG_BASE + i) 0 (by rw [hL.2.1]; unfold BGS_OTREE_SIG_BASE; omega)]
      rw [show BGS_OTREE_SIG_BASE + i - lRes.2.length = i by rw [hL.2.1]; unfold BGS_OTREE_SIG_BASE; omega]
    rw [huAuth]
    simpa using hM.2.2.2

/-! ### HT Functional Correctness (`leafM`, `treehashM`, `honest_correct`) -/

private theorem evalWithAnswerFn_authClimbM_append (h : Hash) (layer tree : Nat) :
    ∀ auth1 auth2 lvl nidx cur,
      evalWithAnswerFn h (authClimbM layer tree lvl nidx (auth1 ++ auth2) cur) =
        evalWithAnswerFn h (authClimbM layer tree (lvl + auth1.length) (nidx / 2 ^ auth1.length)
          auth2 (evalWithAnswerFn h (authClimbM layer tree lvl nidx auth1 cur))) := by
  intro auth1
  induction auth1 with
  | nil => intro auth2 lvl nidx cur; simp [authClimbM]
  | cons sib rest ih =>
    intro auth2 lvl nidx cur
    simp only [List.cons_append, authClimbM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, List.length_cons]
    rw [ih auth2 (lvl + 1) (nidx / 2)]
    rw [show lvl + 1 + rest.length = lvl + (rest.length + 1) by omega]
    rw [Nat.div_div_eq_div_mul, show 2 * 2 ^ rest.length = 2 ^ (rest.length + 1) by rw [pow_succ]; ring]

private theorem evalWithAnswerFn_goChains_append (h : Hash) (layer tree leaf maxStep : Nat)
    (vf : Nat → Nat) :
    ∀ cs1 cs2 ci acc,
      evalWithAnswerFn h (verifyTreeM.goChains layer tree leaf vf maxStep ci (cs1 ++ cs2) acc) =
        evalWithAnswerFn h (verifyTreeM.goChains layer tree leaf vf maxStep (ci + cs1.length) cs2
          ((evalWithAnswerFn h (verifyTreeM.goChains layer tree leaf vf maxStep ci cs1 acc)).reverse)) := by
  intro cs1
  induction cs1 with
  | nil => intro cs2 ci acc; simp [verifyTreeM.goChains]
  | cons nd rest ih =>
    intro cs2 ci acc
    simp only [List.cons_append, verifyTreeM.goChains, evalWithAnswerFn_bind, List.length_cons]
    rw [ih cs2 (ci + 1), show ci + 1 + rest.length = ci + (rest.length + 1) by omega]

theorem evalWithAnswerFn_leafM_spec (h : Hash) (skSeed : BitVec 128)
    (layer tree leaf : Nat) (saveV : Option (Nat → Nat)) (hsv : validSaveV layer saveV) :
    let res := evalWithAnswerFn h (leafM skSeed layer tree leaf saveV)
    res.1 = (evalWithAnswerFn h (leafM skSeed layer tree leaf none)).1 ∧
    (∀ vf, saveV = some vf →
      res.2.length = htL layer ∧
      evalWithAnswerFn h (verifyTreeM layer tree leaf 0 vf res.2 []) = res.1) := by
  set L := htL layer
  set maxStep := htW layer - 1
  have hsplit : ∀ (vf : Nat → Nat) ci s, ci < L → vf ci ≤ maxStep →
      let mid := evalWithAnswerFn h (chainM layer tree leaf ci 0 (maxStep - vf ci) s)
      let e := evalWithAnswerFn h (chainM layer tree leaf ci (maxStep - vf ci) (vf ci) mid)
      e = evalWithAnswerFn h (chainM layer tree leaf ci 0 maxStep s) := by
    intro vf ci s _ hvle
    have hadd := congrArg (evalWithAnswerFn h) (chainM_add layer tree leaf ci (maxStep - vf ci) (vf ci) 0 s)
    rw [evalWithAnswerFn_bind, Nat.zero_add, show maxStep - vf ci + vf ci = maxStep by omega] at hadd
    exact hadd
  have hgo : ∀ rem pair ends endsN saved,
      ends = endsN →
      2 * pair ≤ L → L ≤ 2 * (pair + rem) → 2 * (pair + rem) ≤ L + 1 →
      (∀ vf, saveV = some vf →
        saved.length = 2 * pair ∧
        evalWithAnswerFn h (verifyTreeM.goChains layer tree leaf vf maxStep 0 saved.reverse []) = ends.reverse) →
      let r1 := evalWithAnswerFn h (leafM.goPairs skSeed layer tree leaf saveV L maxStep pair rem ends saved)
      let r0 := evalWithAnswerFn h (leafM.goPairs skSeed layer tree leaf none L maxStep pair rem endsN [])
      r1.1 = r0.1 ∧
      (∀ vf, saveV = some vf →
        r1.2.length = L ∧
        evalWithAnswerFn h (verifyTreeM.goChains layer tree leaf vf maxStep 0 r1.2 []) = r1.1) := by
    intro rem
    induction rem with
    | zero =>
      intro pair ends endsN saved heq h1 h2 _ hinv
      simp only [leafM.goPairs, evalWithAnswerFn_pure, heq, true_and]
      intro vf hvf
      obtain ⟨hlen, hch⟩ := hinv vf hvf
      have hp : 2 * pair = L := by omega
      exact ⟨by simp [hlen, hp], by rw [hch, heq]⟩
    | succ rem ih =>
      intro pair ends endsN saved heq h1 h2 h3 hinv
      unfold leafM.goPairs
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      set ans := h (wirePrfHt layer tree leaf pair skSeed)
      set s0 := seedNode (ans.extractLsb' 0 128)
      set s1 := seedNode (ans.extractLsb' 128 128)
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
        have he0 : evalWithAnswerFn h (chainM layer tree leaf (2 * pair) (maxStep - vf (2 * pair)) (vf (2 * pair))
            (evalWithAnswerFn h (chainM layer tree leaf (2 * pair) 0 (maxStep - vf (2 * pair)) s0))) =
            evalWithAnswerFn h (chainM layer tree leaf (2 * pair) 0 maxStep s0) :=
          hsplit vf (2 * pair) s0 (by omega) (hsv (2 * pair) (by omega))
        set mid0 := evalWithAnswerFn h (chainM layer tree leaf (2 * pair) 0 (maxStep - vf (2 * pair)) s0)
        set e0 := evalWithAnswerFn h (chainM layer tree leaf (2 * pair) 0 maxStep s0)
        rw [he0]
        obtain ⟨hlen, hch⟩ := hinv vf rfl
        have hch1 : evalWithAnswerFn h (verifyTreeM.goChains layer tree leaf vf maxStep 0 (mid0 :: saved).reverse []) =
            (e0 :: ends).reverse := by
          rw [List.reverse_cons, evalWithAnswerFn_goChains_append, hch, List.length_reverse, hlen]
          simp only [Nat.zero_add, verifyTreeM.goChains, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
            List.reverse_cons, List.reverse_reverse, he0]
        by_cases hci1 : 2 * pair + 1 < L
        · simp only [hci1, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
          have he1 : evalWithAnswerFn h (chainM layer tree leaf (2 * pair + 1) (maxStep - vf (2 * pair + 1)) (vf (2 * pair + 1))
              (evalWithAnswerFn h (chainM layer tree leaf (2 * pair + 1) 0 (maxStep - vf (2 * pair + 1)) s1))) =
              evalWithAnswerFn h (chainM layer tree leaf (2 * pair + 1) 0 maxStep s1) :=
            hsplit vf (2 * pair + 1) s1 hci1 (hsv (2 * pair + 1) hci1)
          set mid1 := evalWithAnswerFn h (chainM layer tree leaf (2 * pair + 1) 0 (maxStep - vf (2 * pair + 1)) s1)
          set e1 := evalWithAnswerFn h (chainM layer tree leaf (2 * pair + 1) 0 maxStep s1)
          rw [he1]
          have hch2 : evalWithAnswerFn h (verifyTreeM.goChains layer tree leaf vf maxStep 0 (mid1 :: mid0 :: saved).reverse []) =
              (e1 :: e0 :: ends).reverse := by
            rw [List.reverse_cons, evalWithAnswerFn_goChains_append, hch1, List.length_reverse, List.length_cons, hlen]
            simp only [Nat.zero_add, verifyTreeM.goChains, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
              List.reverse_cons, List.reverse_reverse, he1]
          exact ih (pair + 1) _ _ _ (by simp [heq]) (by omega) (by omega) (by omega) (fun vf' hvf' => by
            injection hvf' with hEq; subst hEq
            exact ⟨by simp [hlen]; omega, hch2⟩)
        · simp only [hci1, ↓reduceIte]
          have hrem0 : rem = 0 := by omega
          subst hrem0
          have hL : 2 * pair + 1 = L := by omega
          simp only [leafM.goPairs, evalWithAnswerFn_pure, heq, true_and]
          intro vf' hvf'
          injection hvf' with hEq; subst hEq
          exact ⟨by simp [hlen, hL], by rw [hch1, heq]⟩
  have hres := hgo ((L + 1) / 2) 0 [] [] [] rfl (by omega) (by omega) (by omega)
    (fun vf _ => ⟨rfl, by simp [verifyTreeM.goChains]⟩)
  unfold leafM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  constructor
  · rw [hres.1]
  · intro vf hvf
    obtain ⟨hlen, hch⟩ := hres.2 vf hvf
    refine ⟨hlen, ?_⟩
    unfold verifyTreeM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, authClimbM, evalWithAnswerFn_pure]
    rw [hch]

/-- `treehashM` roots at height `height` are narrow exactly when that level is. -/
theorem treehashM_root_nz (h : Hash) (skSeed : BitVec 128) (layer tree : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) :
    ∀ height base,
      nz (htNarrow layer height)
          (evalWithAnswerFn h (treehashM skSeed layer tree targetLeaf saveV height base)).1 =
        (evalWithAnswerFn h (treehashM skSeed layer tree targetLeaf saveV height base)).1 := by
  intro height base
  cases height with
  | zero =>
    unfold treehashM leafM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, nz_nz]
  | succ height =>
    unfold treehashM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    cases targetLeaf with
    | none => simp only [evalWithAnswerFn_pure, nz_nz]
    | some tl => dsimp only; split_ifs <;> simp only [evalWithAnswerFn_pure, nz_nz]

theorem evalWithAnswerFn_treehashM_spec (h : Hash) (skSeed : BitVec 128)
    (layer tree : Nat) (targetLeaf : Option Nat) (saveV : Option (Nat → Nat))
    (hsv : validSaveV layer saveV) :
    ∀ height base,
      let res := evalWithAnswerFn h (treehashM skSeed layer tree targetLeaf saveV height base)
      res.1 = (evalWithAnswerFn h (treehashM skSeed layer tree none none height base)).1 ∧
      (∀ tl vf, targetLeaf = some tl → saveV = some vf → tl / 2 ^ height = base →
        res.2.2.length = htL layer ∧
        res.2.1.length = height ∧
        evalWithAnswerFn h (verifyTreeM layer tree tl height vf res.2.2 res.2.1) = res.1) := by
  intro height
  induction height with
  | zero =>
    intro base
    unfold treehashM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have hsv' : validSaveV layer (match targetLeaf with | some tl => if tl = base then saveV else none | none => none) := by
      cases targetLeaf with
      | none => trivial
      | some tl =>
        by_cases heq : tl = base
        · simp only [heq, ↓reduceIte]; exact hsv
        · simp only [heq, ↓reduceIte]; trivial
    have hlf := evalWithAnswerFn_leafM_spec h skSeed layer tree base _ hsv'
    refine ⟨hlf.1, fun tl vf htl hvf hdiv => ?_⟩
    subst htl hvf
    simp only [pow_zero, Nat.div_one] at hdiv
    subst hdiv
    simp only [↓reduceIte] at hlf ⊢
    obtain ⟨hlen, hv⟩ := hlf.2 vf rfl
    exact ⟨hlen, rfl, hv⟩
  | succ height ih =>
    intro base
    unfold treehashM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have ihL := ih (2 * base)
    have ihR := ih (2 * base + 1)
    set resL := evalWithAnswerFn h (treehashM skSeed layer tree targetLeaf saveV height (2 * base))
    set resR := evalWithAnswerFn h (treehashM skSeed layer tree targetLeaf saveV height (2 * base + 1))
    set root := nz (htNarrow layer (height + 1)) (ansNode (h (wireH layer tree base height resL.1 resR.1)))
    have hfst : (evalWithAnswerFn h (match targetLeaf with
        | none => pure (root, [], [])
        | some tl =>
            if tl / 2 ^ height = 2 * base then pure (root, resL.2.1 ++ [resR.1], resL.2.2)
            else if tl / 2 ^ height = 2 * base + 1 then pure (root, resR.2.1 ++ [resL.1], resR.2.2)
            else pure (root, [], []))).1 = root := by
      cases targetLeaf with
      | none => rfl
      | some tl => dsimp only; split_ifs <;> rfl
    have hfixL : nz (htNarrow layer height) resL.1 = resL.1 :=
      treehashM_root_nz h skSeed layer tree targetLeaf saveV height (2 * base)
    have hfixR : nz (htNarrow layer height) resR.1 = resR.1 :=
      treehashM_root_nz h skSeed layer tree targetLeaf saveV height (2 * base + 1)
    refine ⟨?_, fun tl vf htl hvf hdiv => ?_⟩
    · rw [hfst]
      simp only [evalWithAnswerFn_pure, root]
      rw [ihL.1, ihR.1]
    · subst htl hvf
      dsimp only
      have hcases : tl / 2 ^ height = 2 * base ∨ tl / 2 ^ height = 2 * base + 1 := by
        have h2 : (tl / 2 ^ height) / 2 = base := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hdiv
        omega
      rcases hcases with hL | hR
      · simp only [hL, ↓reduceIte, evalWithAnswerFn_pure]
        obtain ⟨hsvL, hlenL, hverL⟩ := ihL.2 tl vf rfl rfl hL
        refine ⟨hsvL, by simp [hlenL], ?_⟩
        unfold verifyTreeM at hverL ⊢
        simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hverL ⊢
        rw [evalWithAnswerFn_authClimbM_append, hverL, hlenL, Nat.zero_add, hL]
        simp only [authClimbM, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
          evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, root, hfixR]
      · have hne : ¬ (2 * base + 1 = 2 * base) := by omega
        simp only [hR, hne, ↓reduceIte, evalWithAnswerFn_pure]
        obtain ⟨hsvR, hlenR, hverR⟩ := ihR.2 tl vf rfl rfl hR
        refine ⟨hsvR, by simp [hlenR], ?_⟩
        unfold verifyTreeM at hverR ⊢
        simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hverR ⊢
        rw [evalWithAnswerFn_authClimbM_append, hverR, hlenR, Nat.zero_add, hR]
        have hmod : (2 * base + 1) % 2 ≠ 0 := by omega
        have hdv : (2 * base + 1) / 2 = base := by omega
        simp only [authClimbM, hmod, ↓reduceIte, hdv,
          evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, root, hfixL]

theorem htSigBase_step (l : Nat) (hl : l < D_LAYERS) :
    htSigBase l + htL l + htHeight l = htSigBase (l + 1) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

theorem htSigBase_le (l : Nat) : htSigBase l ≤ TOTAL_NODES := by
  unfold htSigBase TOTAL_NODES; split <;> omega

/-! ### Verification ignores the high bits of narrow signature nodes -/

theorem sigNarrow_lt56 : ∀ k < 56, sigNarrow k = false := by decide +kernel

theorem sigNarrow_uAuth : ∀ i < BGS_U, sigNarrow (BGS_OTREE_SIG_BASE + i) = bgsMerkleNarrow i := by
  unfold BGS_U BGS_OTREE_SIG_BASE; decide +kernel

theorem sigNarrow_htChain : ∀ l < D_LAYERS, ∀ i < htL l, sigNarrow (htSigBase l + i) = false := by
  unfold D_LAYERS; decide +kernel

theorem sigNarrow_htAuth : ∀ l < D_LAYERS, ∀ i < htHeight l,
    sigNarrow (htSigBase l + htL l + i) = htNarrow l i := by
  unfold D_LAYERS; decide +kernel

theorem sliceNodes_sanitize_getD (nodes : Fin TOTAL_NODES → Node) (start len i : Nat) (hi : i < len) :
    (sliceNodes (sanitizeSig ⟨0, nodes, 0, fun _ => 0⟩).nodes start len).getD i 0 =
      nz (sigNarrow (start + i)) ((sliceNodes nodes start len).getD i 0) := by
  simp only [sliceNodes, sanitizeSig, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]
  split_ifs
  · rfl
  · exact (nz_zero _).symm

theorem sliceNodes_sanitize_eq (nodes : Fin TOTAL_NODES → Node) (start len : Nat)
    (hw : ∀ i < len, sigNarrow (start + i) = false) :
    sliceNodes (sanitizeSig ⟨0, nodes, 0, fun _ => 0⟩).nodes start len = sliceNodes nodes start len := by
  simp only [sliceNodes, sanitizeSig]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  split_ifs <;> simp [hw i hi, nz]

theorem authClimbM_congr (layer tree : Nat) : ∀ (xs ys : List Node) (lvl idx : Nat) (cur : Node),
    xs.length = ys.length →
    (∀ i < xs.length, nz (htNarrow layer (lvl + i)) (xs.getD i 0) = nz (htNarrow layer (lvl + i)) (ys.getD i 0)) →
    authClimbM layer tree lvl idx xs cur = authClimbM layer tree lvl idx ys cur := by
  intro xs
  induction xs with
  | nil => intro ys _ _ _ hl _; cases ys with | nil => rfl | cons _ _ => simp at hl
  | cons x xs ih =>
    intro ys lvl idx cur hl hc
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have h0 := hc 0 (by simp)
      simp only [Nat.add_zero, List.getD_cons_zero] at h0
      simp only [authClimbM, h0]
      congr 1; funext ans
      exact ih ys (lvl + 1) (idx / 2) _ (by simpa using hl) (fun i hi => by
        have := hc (i + 1) (by simp; omega)
        simpa [show lvl + (i + 1) = lvl + 1 + i by omega] using this)

theorem bgsVerifyMerkleM_congr (pos : Nat) : ∀ (xs ys : List Node) (lvl idx : Nat) (cur : Node),
    xs.length = ys.length →
    (∀ i < xs.length, nz (bgsMerkleNarrow (lvl + i)) (xs.getD i 0) = nz (bgsMerkleNarrow (lvl + i)) (ys.getD i 0)) →
    bgsVerifyMerkleM pos lvl idx xs cur = bgsVerifyMerkleM pos lvl idx ys cur := by
  intro xs
  induction xs with
  | nil => intro ys _ _ _ hl _; cases ys with | nil => rfl | cons _ _ => simp at hl
  | cons x xs ih =>
    intro ys lvl idx cur hl hc
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have h0 := hc 0 (by simp)
      simp only [Nat.add_zero, List.getD_cons_zero] at h0
      simp only [bgsVerifyMerkleM, h0]
      congr 1; funext ans
      exact ih ys (lvl + 1) (idx / 2) _ (by simpa using hl) (fun i hi => by
        have := hc (i + 1) (by simp; omega)
        simpa [show lvl + (i + 1) = lvl + 1 + i by omega] using this)

theorem verifyTreeM_auth_congr (layer tree leaf height : Nat) (vf : Nat → Nat) (chains auth auth' : List Node)
    (hl : auth.length = auth'.length)
    (hc : ∀ i < auth.length, nz (htNarrow layer i) (auth.getD i 0) = nz (htNarrow layer i) (auth'.getD i 0)) :
    verifyTreeM layer tree leaf height vf chains auth = verifyTreeM layer tree leaf height vf chains auth' := by
  simp only [verifyTreeM]
  congr 1; funext e; congr 1; funext a
  exact authClimbM_congr layer tree auth auth' 0 leaf _ hl (fun i hi => by simpa using hc i hi)

theorem verifyHtLoop_sanitize (nodes : Fin TOTAL_NODES → Node) (ctrs : Fin D_LAYERS → BitVec 24) :
    ∀ rem remPos cur, rem ≤ D_LAYERS →
      verifyHtLoop (sanitizeSig ⟨0, nodes, 0, fun _ => 0⟩).nodes ctrs rem remPos cur =
        verifyHtLoop nodes ctrs rem remPos cur := by
  intro rem
  induction rem with
  | zero => intro _ _ _; rfl
  | succ rem ih =>
    intro remPos cur hrem
    simp only [verifyHtLoop]
    congr 1; funext wAns
    split
    · rfl
    · rename_i vHt _
      set l := D_LAYERS - (rem + 1)
      have hl : l < D_LAYERS := by simp only [l, D_LAYERS]; omega
      rw [sliceNodes_sanitize_eq nodes (htSigBase l) (htL l) (fun i hi => sigNarrow_htChain l hl i hi)]
      rw [verifyTreeM_auth_congr _ _ _ _ _ _ _ (sliceNodes nodes (htSigBase l + htL l) (htHeight l))
        (by simp [sliceNodes]) (fun i hi => by
          have hi' : i < htHeight l := by simpa [sliceNodes] using hi
          rw [sliceNodes_sanitize_getD nodes _ _ i hi', sigNarrow_htAuth l hl i hi', nz_nz])]
      congr 1; funext nr
      exact ih _ _ (by omega)

theorem bgsVerifyLayersM_sanitize (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node) :
    ∀ rem cur, bgsVerifyLayersM gd (sanitizeSig ⟨0, nodes, 0, fun _ => 0⟩).nodes rem cur =
      bgsVerifyLayersM gd nodes rem cur := by
  intro rem
  induction rem with
  | zero => intro _; rfl
  | succ rem ih =>
    intro cur
    simp only [bgsVerifyLayersM]
    have hb : bgsLayerSigBase rem ≤ 49 := by unfold bgsLayerSigBase BGS_R BGS_L; omega
    rw [sliceNodes_sanitize_eq nodes _ _ (fun i hi => sigNarrow_lt56 _ (by
      simp only [BGS_L] at hi; omega))]
    congr 1; funext nr
    exact ih _

theorem bgsVerifyFtsM_sanitize (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node) :
    bgsVerifyFtsM gd (sanitizeSig ⟨0, nodes, 0, fun _ => 0⟩).nodes = bgsVerifyFtsM gd nodes := by
  simp only [bgsVerifyFtsM]
  rw [bgsVerifyLayersM_sanitize]
  apply bind_congr; intro r0
  apply bgsVerifyMerkleM_congr _ _ _ _ _ _ (by simp [sliceNodes])
  intro i hi
  have hi' : i < BGS_U := by simpa [sliceNodes] using hi
  rw [sliceNodes_sanitize_getD nodes _ _ i hi', sigNarrow_uAuth i hi', Nat.zero_add, nz_nz]

theorem verifyHtLoop_sanitize_top (nodes : Fin TOTAL_NODES → Node) (ctrs : Fin D_LAYERS → BitVec 24)
    (remPos : Nat) (cur : Node) :
    verifyHtLoop (sanitizeSig ⟨0, nodes, 0, fun _ => 0⟩).nodes ctrs D_LAYERS remPos cur =
      verifyHtLoop nodes ctrs D_LAYERS remPos cur :=
  verifyHtLoop_sanitize nodes ctrs D_LAYERS remPos cur le_rfl

theorem sanitizeSig_nodes (p : ParsedSig) :
    (sanitizeSig p).nodes = (sanitizeSig ⟨0, p.nodes, 0, fun _ => 0⟩).nodes := rfl

private def remPosBound : Nat → Nat
  | 0 => 1
  | 1 => 2 ^ 8
  | 2 => 2 ^ 17
  | 3 => 2 ^ 27
  | _ => 2 ^ 37

private theorem signHtLoop_counter_bounds (h : Hash) (seed : BitVec 128) (rem pos : Nat) (root : Node)
    (ns : List Node) (cs : List (BitVec 24)) (ons : List Node) (ocs : List (BitVec 24))
    (hrem : rem ≤ D_LAYERS) (hlenC : cs.length = D_LAYERS - rem)
    (good : ∀ i < cs.length, (cs.reverse.getD i 0).toNat < htMaxCtr i)
    (signed : evalWithAnswerFn h (signHtLoop seed rem pos root ns cs) = some (ons, ocs)) :
    ocs.length = D_LAYERS ∧ ∀ i < D_LAYERS, (ocs.getD i 0).toNat < htMaxCtr i := by
  induction rem generalizing pos root ns cs with
  | zero =>
    simp only [signHtLoop, evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at signed
    rcases signed with ⟨_, rfl⟩
    simp only [Nat.sub_zero] at hlenC
    exact ⟨by simpa using hlenC, fun i hi => good i (by omega)⟩
  | succ rem ih =>
    unfold signHtLoop at signed
    rw [evalWithAnswerFn_bind] at signed
    set l := D_LAYERS - (rem + 1)
    generalize hs : evalWithAnswerFn h (searchLoop _ (decodeWots l) (htMaxCtr l) 0) = found at signed
    cases found with
    | none => simp at signed
    | some pair =>
      rcases pair with ⟨ctr, digits⟩
      obtain ⟨_, hc, _⟩ := evalWithAnswerFn_searchLoop_some h _ _ (htMaxCtr l) 0 ctr digits hs
      simp only [evalWithAnswerFn_bind] at signed
      refine ih _ _ _ (BitVec.ofNat 24 ctr :: cs) (by omega) (by simp [hlenC]; omega) ?_ signed
      intro i hi
      rw [List.reverse_cons]
      by_cases hilt : i < cs.length
      · rw [getD_append_left _ _ i 0 (by simpa using hilt)]
        exact good i hilt
      · have hiEq : i = l := by simp only [List.length_cons] at hi; omega
        rw [getD_append_right _ _ i 0 (by simp; omega)]
        simp only [hiEq]
        have hsub0 : l - cs.reverse.length = 0 := by simp [hlenC, l]
        rw [hsub0, List.getD_cons_zero, BitVec.toNat_ofNat]
        exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega : ctr < htMaxCtr l)

theorem honest_correct (h : Hash) (sk : SecretKey) (msg : Message)
    (pk : PublicKey) (sig : Bytes S_BYTES)
    (hkg : evalWithAnswerFn h (keygenIdeal sk) = some pk)
    (hsg : evalWithAnswerFn h (signIdeal (sk, msg)) = some sig) :
    evalWithAnswerFn h (verifyIdeal (msg, pk, sig)) = some () := by
  unfold keygenIdeal at hkg
  rw [evalWithAnswerFn_bind] at hkg
  generalize hkg_th : evalWithAnswerFn h (treehashM (skSeedOf sk) 3 0 none none (htHeight 3) 0) = kgRes at hkg
  rcases kgRes with ⟨topRoot, kgAuth, kgSv⟩
  simp only [evalWithAnswerFn_pure, Option.some.injEq] at hkg
  unfold signIdeal at hsg
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hsg
  set r := (h (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128
  cases hf : evalWithAnswerFn h (searchLoop (fun c => wireHMsg c r msg) decodeHMsg M_FTS 0) with
  | none => rw [hf] at hsg; simp at hsg
  | some pFts =>
    rw [hf] at hsg
    rcases pFts with ⟨ctrFts, gd⟩
    obtain ⟨_, hctrFtsLt, hdecHMsg⟩ := evalWithAnswerFn_searchLoop_some h _ _ M_FTS 0 ctrFts gd hf
    simp only [evalWithAnswerFn_bind] at hsg
    set ftsRes := evalWithAnswerFn h (bgsSignFtsM (skSeedOf sk) gd)
    cases hht : evalWithAnswerFn h (signHtLoop (skSeedOf sk) D_LAYERS gd.pos.toNat ftsRes.1 ftsRes.2 []) with
    | none => rw [hht] at hsg; simp at hsg
    | some htRes =>
      rw [hht] at hsg
      rcases htRes with ⟨allNodes, ctrsHt⟩
      simp only [evalWithAnswerFn_pure, Option.some.injEq] at hsg
      set pSig : ParsedSig := {
        r := r
        nodes := fun k => allNodes.getD k.val 0
        ctrFts := BitVec.ofNat 26 ctrFts
        ctrsHt := fun l => ctrsHt.getD l.val 0
      }
      have hftsSpec := evalWithAnswerFn_bgsSignFtsM_spec h (skSeedOf sk) gd
      have htopEq0 : topRoot = (evalWithAnswerFn h (treehashM (skSeedOf sk) 3 0 none none (htHeight 3) 0)).1 := by
        rw [hkg_th]
      have hhtInv : ∀ rem remPos curRoot accNodes accCtrs resNodes resCtrs,
          rem ≤ D_LAYERS →
          remPos < remPosBound rem →
          accNodes.length = htSigBase (D_LAYERS - rem) →
          accCtrs.length = D_LAYERS - rem →
          (rem = 0 → curRoot = topRoot) →
          evalWithAnswerFn h (signHtLoop (skSeedOf sk) rem remPos curRoot accNodes accCtrs) = some (resNodes, resCtrs) →
          (∀ i < accNodes.length, resNodes.getD i 0 = accNodes.getD i 0) ∧
          (∀ i < accCtrs.length, resCtrs.getD i 0 = accCtrs.reverse.getD i 0) ∧
          evalWithAnswerFn h (verifyHtLoop (fun k => resNodes.getD k.val 0) (fun l => resCtrs.getD l.val 0)
            rem remPos curRoot) = some topRoot := by
        intro rem
        induction rem with
        | zero =>
          intro remPos curRoot accNodes accCtrs resNodes resCtrs _ _ _ _ htop hEq
          simp only [signHtLoop, evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at hEq
          rcases hEq with ⟨rfl, rfl⟩
          refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_⟩
          simp [verifyHtLoop, htop rfl]
        | succ rem ih =>
          intro remPos curRoot accNodes accCtrs resNodes resCtrs hrem hposB hlenN hlenC _ hEq
          unfold signHtLoop at hEq
          rw [evalWithAnswerFn_bind] at hEq
          set l := D_LAYERS - (rem + 1)
          set hl := htHeight l
          set leaf := remPos % 2 ^ hl
          set tree := remPos / 2 ^ hl
          cases hs : evalWithAnswerFn h (searchLoop (fun c => wireHWots l tree leaf c curRoot) (decodeWots l) (htMaxCtr l) 0) with
          | none => rw [hs] at hEq; simp at hEq
          | some pWots =>
            rw [hs] at hEq
            rcases pWots with ⟨ctrL, vHt⟩
            obtain ⟨_, hctrLt, hdecWots⟩ := evalWithAnswerFn_searchLoop_some h _ _ (htMaxCtr l) 0 ctrL vHt hs
            dsimp only at hEq
            rw [evalWithAnswerFn_bind] at hEq
            set vf : Nat → Nat := htVf vHt
            have hsv : validSaveV l (some vf) :=
              htVf_validSaveV ((decodeWots_some_iff _ _ vHt).mp hdecWots).2
            have hdiv : leaf / 2 ^ hl = 0 := Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity))
            have hthAll := evalWithAnswerFn_treehashM_spec h (skSeedOf sk) l tree (some leaf) (some vf) hsv hl 0
            generalize hthEq : evalWithAnswerFn h (treehashM (skSeedOf sk) l tree (some leaf) (some vf) hl 0) = th at hEq
            rw [hthEq] at hthAll
            rcases th with ⟨nextRoot, authL, chainsL⟩
            obtain ⟨hlenCh, hlenAuth, hverTree⟩ := hthAll.2 leaf vf rfl rfl hdiv
            dsimp only at hlenCh hlenAuth hverTree hEq
            have hlLt : l < D_LAYERS := by dsimp only [l]; unfold D_LAYERS at *; omega
            have hnextLenN : (accNodes ++ chainsL ++ authL).length = htSigBase (D_LAYERS - rem) := by
              have hstep := htSigBase_step l hlLt
              have hsucc : l + 1 = D_LAYERS - rem := by omega
              simp only [List.length_append, hlenN, hlenCh, hlenAuth]
              rw [← hsucc]; exact hstep
            have hnextLenC : (BitVec.ofNat 24 ctrL :: accCtrs).length = D_LAYERS - rem := by
              simp only [List.length_cons, hlenC]; omega
            have htreeB : tree < remPosBound rem := by
              have hdivPow : remPosBound (rem + 1) = 2 ^ hl * remPosBound rem := by
                have hcases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 := by unfold D_LAYERS at hrem; omega
                rcases hcases with rfl | rfl | rfl | rfl <;>
                  (simp only [remPosBound, hl, l, D_LAYERS, htHeight]; norm_num)
              exact Nat.div_lt_of_lt_mul (by rw [← hdivPow]; exact hposB)
            have htopNext : rem = 0 → nextRoot = topRoot := by
              intro hrem0
              subst hrem0
              have hl3 : l = 3 := by simp [l, D_LAYERS]
              have htree0 : tree = 0 := by simp [remPosBound] at htreeB; omega
              have htopEq := hthAll.1
              dsimp only at htopEq
              simp only [hl3, htree0, hl] at htopEq
              exact htopEq.trans htopEq0.symm
            obtain ⟨hpresN, hpresC, hihVer⟩ := ih tree nextRoot (accNodes ++ chainsL ++ authL)
              (BitVec.ofNat 24 ctrL :: accCtrs) resNodes resCtrs (by omega) htreeB hnextLenN hnextLenC htopNext hEq
            refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
            · rw [hpresN i (by simp [List.length_append]; omega)]
              rw [List.append_assoc, getD_append_left _ _ i 0 hi]
            · rw [hpresC i (by simp [List.length_cons]; omega)]
              rw [List.reverse_cons, getD_append_left _ _ i 0 (by simp [hi])]
            · unfold verifyHtLoop
              rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
              have hctrGet : resCtrs.getD l 0 = BitVec.ofNat 24 ctrL := by
                rw [hpresC l (by simp [List.length_cons, hlenC, l])]
                rw [List.reverse_cons, getD_append_right _ _ l 0 (by simp [hlenC, l])]
                simp [hlenC, l]
              have hctrNat : (resCtrs.getD l 0).toNat = ctrL := by
                rw [hctrGet, BitVec.toNat_ofNat]
                have hle24 : htMaxCtr l ≤ 2 ^ 24 := by unfold htMaxCtr htCtrBits; decide
                exact Nat.mod_eq_of_lt (lt_of_lt_of_le (by omega : ctrL < htMaxCtr l) hle24)
              have hdec' : decodeWots l (h (wireHWots l tree leaf (resCtrs.getD l 0).toNat curRoot)) = some vHt := by
                rw [hctrNat]; exact hdecWots
              change evalWithAnswerFn h (match decodeWots l (h (wireHWots l tree leaf (resCtrs.getD l 0).toNat curRoot)) with
                | none => pure none
                | some vHt' => do
                    let nextRoot ← verifyTreeM l tree leaf hl (htVf vHt')
                      (sliceNodes (fun k => resNodes.getD k.val 0) (htSigBase l) (htL l))
                      (sliceNodes (fun k => resNodes.getD k.val 0) (htSigBase l + htL l) hl)
                    verifyHtLoop (fun k => resNodes.getD k.val 0) (fun l' => resCtrs.getD l'.val 0) rem tree nextRoot) = some topRoot
              rw [hdec']
              dsimp only
              rw [evalWithAnswerFn_bind]
              have hbase : htSigBase l = accNodes.length := hlenN.symm
              have hboundN : htSigBase l + htL l + hl ≤ TOTAL_NODES := by
                rw [htSigBase_step l hlLt]; exact htSigBase_le _
              have hchEq : sliceNodes (fun k => resNodes.getD k.val 0) (htSigBase l) (htL l) = chainsL := by
                apply sliceNodes_eq _ (htSigBase l) (htL l) chainsL hlenCh (by omega)
                intro i hi
                dsimp only
                rw [hpresN (htSigBase l + i) (by simp [List.length_append, hbase, hlenCh]; omega)]
                rw [getD_append_left (accNodes ++ chainsL) authL _ 0 (by simp [List.length_append, hbase, hlenCh]; omega)]
                rw [getD_append_right accNodes chainsL _ 0 (by omega)]
                rw [show htSigBase l + i - accNodes.length = i by omega]
              have hauthEq : sliceNodes (fun k => resNodes.getD k.val 0) (htSigBase l + htL l) hl = authL := by
                apply sliceNodes_eq _ (htSigBase l + htL l) hl authL hlenAuth hboundN
                intro i hi
                dsimp only
                rw [hpresN (htSigBase l + htL l + i) (by simp [List.length_append, hbase, hlenCh, hlenAuth]; omega)]
                rw [getD_append_right (accNodes ++ chainsL) authL _ 0 (by simp [List.length_append, hbase, hlenCh])]
                have hsub : htSigBase l + htL l + i - (accNodes ++ chainsL).length = i := by
                  simp only [List.length_append, hbase, hlenCh]; omega
                rw [hsub]
              rw [hchEq, hauthEq, hverTree]
              exact hihVer
      have hposB4 : gd.pos.toNat < remPosBound D_LAYERS := by
        simpa [remPosBound, D_LAYERS] using gd.pos.isLt
      obtain ⟨hhtPresN, _, hhtVer⟩ := hhtInv D_LAYERS gd.pos.toNat ftsRes.1 ftsRes.2 [] allNodes ctrsHt
        le_rfl hposB4 (by simpa [htSigBase, D_LAYERS, FTS_NODES] using hftsSpec.2.1) (by simp [D_LAYERS])
        (by simp [D_LAYERS]) hht
      have hctrBounds := signHtLoop_counter_bounds h _ _ _ _ _ [] _ _ le_rfl (by simp [D_LAYERS]) (by simp) hht
      have hfits : Encodable pSig := fun l => hctrBounds.2 l.val l.isLt
      rw [← hsg]
      unfold verifyIdeal
      simp only [decodeSig_encodeSig pSig hfits, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      simp only [sanitizeSig_nodes, bgsVerifyFtsM_sanitize, verifyHtLoop_sanitize_top]
      simp only [sanitizeSig]
      have hftsNat : pSig.ctrFts.toNat = ctrFts := by
        simp only [pSig, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by simpa [M_FTS, FTS_CTR_BITS] using hctrFtsLt)
      have hdecH' : decodeHMsg (h (wireHMsg pSig.ctrFts.toNat pSig.r msg)) = some gd := by
        rw [hftsNat]; exact hdecHMsg
      rw [hdecH']
      simp only [evalWithAnswerFn_bind]
      have hftsNodes : ∀ k : Fin TOTAL_NODES, k.val < FTS_NODES → pSig.nodes k = ftsRes.2.getD k.val 0 := by
        intro k hk
        exact hhtPresN k.val (by rw [hftsSpec.2.1]; exact hk)
      rw [hftsSpec.2.2 pSig.nodes hftsNodes]
      change evalWithAnswerFn h (match evalWithAnswerFn h (verifyHtLoop pSig.nodes pSig.ctrsHt D_LAYERS gd.pos.toNat ftsRes.1) with
        | none => pure none
        | some tr => if nodeLo tr = pk then pure (some ()) else pure none) = some ()
      rw [hhtVer]
      simp only [evalWithAnswerFn_pure, hkg, ↓reduceIte]

end ShrincsGolfCandidate.Bgs4.Scheme
