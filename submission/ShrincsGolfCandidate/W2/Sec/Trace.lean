import ShrincsGolfCandidate.W2.Sec.FtsCoverage
import ShrincsGolfCandidate.W2.Sec.WotsC

/-!
# Wave 2 Top-Down Strong-EUF-CMA Forgery Classification

Pure, deterministic classification of any fresh accepted `(m*, sig*)` pair
(`¬ log.Contains m* sig*`, including a second valid signature on an already-signed
message `m*`!) against the honest Wave 2 hypertree `(9, 9, 9, 9, 8)`, WOTS+C
`(w = 64, ℓ = 20, S_t = 660)`, and FORS `(k = 8, a = 14)` structure.

Proves:
1. `merkleClimb_eq_target_cases`: climbing an authentication path of height `h` to
   the honest root implies either exact leaf + auth-path equality or a Merkle `H_node`
   target collision.
2. `xmssLayer_forgery_cases`: soundness of one XMSS + WOTS+C layer (both unsigned and
   honestly signed instances).
3. `hypertree_forgery_cases`: induction across all 5 layers `(4 → 3 → 2 → 1 → 0)`.
4. `fors_forgery_cases`: soundness of FORS 8-root combiner + 8 height-14 trees + leaf hashes.
5. `strong_euf_classification`: if no circuit target collision, no hidden-input guess,
   and no WOTS+C exact-digit collision occurred, then `(m*, R*, powCtr*)` is strictly
   distinct from every logged honest signature's `(m_i, R_i, powCtr_i)` and its `H_msg`
   output passes PoW and is FORS-covered by the signing log!
-/

namespace ShrincsGolfCandidate.W2.Sec.Trace

open ShrincsGolf
open ShrincsGolfCandidate.W2.Sec.Occupancy
open ShrincsGolfCandidate.W2.Sec.FtsCoverage
open ShrincsGolfCandidate.W2.Sec.WotsC

/-! ### 1. Generic Binary Merkle Tree Climb Soundness -/

/-- Climb `h` levels of a binary Merkle tree starting at level `lvl`, node index `idx`,
value `cur`, using authentication path `auth : Fin h → BitVec 128`.
Bit `0` of `idx` selects left (`0`) vs right (`1`) child; parent index is `idx / 2`. -/
def merkleClimb (nodeHash : Nat → Nat → BitVec 128 → BitVec 128 → BitVec 128) :
    (h : Nat) → (lvl : Nat) → (idx : Nat) → (Fin h → BitVec 128) → BitVec 128 → BitVec 128
  | 0, _, _, _, cur => cur
  | h + 1, lvl, idx, auth, cur =>
      let sib := auth 0
      let parent :=
        if idx % 2 = 0 then nodeHash lvl (idx / 2) cur sib
        else nodeHash lvl (idx / 2) sib cur
      merkleClimb nodeHash h (lvl + 1) (idx / 2) (fun i => auth i.succ) parent

/-- Honest sibling value at step `i` along the path from `(lvl, idx)`. -/
def honestSibling (honestNode : Nat → Nat → BitVec 128) (lvl idx : Nat) (i : Nat) : BitVec 128 :=
  let nodeIdx := idx / 2 ^ i
  let sibIdx := if nodeIdx % 2 = 0 then nodeIdx + 1 else nodeIdx - 1
  honestNode (lvl + i) sibIdx

/-- A Merkle node target collision: a differing child pair hashes to the honest parent. -/
def MerkleCollision (nodeHash : Nat → Nat → BitVec 128 → BitVec 128 → BitVec 128)
    (honestNode : Nat → Nat → BitVec 128) (lvlBase h : Nat) : Prop :=
  ∃ (step : Nat) (pidx : Nat) (l r : BitVec 128),
    step < h ∧
    (l, r) ≠ (honestNode (lvlBase + step) (2 * pidx), honestNode (lvlBase + step) (2 * pidx + 1)) ∧
    nodeHash (lvlBase + step) pidx l r = honestNode (lvlBase + step + 1) pidx

/-- If `merkleClimb` reaches the honest root `honestNode (lvl + h) (idx / 2^h)`, then either
the leaf and entire authentication path match their honest values, or a Merkle node target
collision occurred at some level `< h`. -/
theorem merkleClimb_eq_target_cases
    (nodeHash : Nat → Nat → BitVec 128 → BitVec 128 → BitVec 128)
    (honestNode : Nat → Nat → BitVec 128)
    (_hhonest : ∀ lvl pidx,
      honestNode (lvl + 1) pidx =
        nodeHash lvl pidx (honestNode lvl (2 * pidx)) (honestNode lvl (2 * pidx + 1))) :
    ∀ (h lvl idx : Nat) (auth : Fin h → BitVec 128) (cur : BitVec 128),
      merkleClimb nodeHash h lvl idx auth cur = honestNode (lvl + h) (idx / 2 ^ h) →
      (cur = honestNode lvl idx ∧ ∀ i : Fin h, auth i = honestSibling honestNode lvl idx i.val) ∨
      MerkleCollision nodeHash honestNode lvl h := by
  intro h
  induction h with
  | zero =>
      intro lvl idx auth cur hroot
      simp only [merkleClimb, Nat.add_zero, pow_zero, Nat.div_one] at hroot
      exact Or.inl ⟨hroot, fun i => Fin.elim0 i⟩
  | succ h ih =>
      intro lvl idx auth cur hroot
      simp only [merkleClimb] at hroot
      have hdiv : (idx / 2) / 2 ^ h = idx / 2 ^ (h + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ']
      have hadd : lvl + 1 + h = lvl + (h + 1) := by omega
      rw [← hadd, ← hdiv] at hroot
      let sib := auth 0
      let parent :=
        if idx % 2 = 0 then nodeHash lvl (idx / 2) cur sib
        else nodeHash lvl (idx / 2) sib cur
      rcases ih (lvl + 1) (idx / 2) (fun i => auth i.succ) parent hroot with
        ⟨hpar, htail⟩ | ⟨step, pidx, l, r, hlt, hne, heq⟩
      · -- Parent equals `honestNode (lvl + 1) (idx / 2)`.
        by_cases hmod : idx % 2 = 0
        · have hleft : 2 * (idx / 2) = idx := by omega
          have hright : 2 * (idx / 2) + 1 = idx + 1 := by omega
          have hpar' : nodeHash lvl (idx / 2) cur sib = honestNode (lvl + 1) (idx / 2) := by
            simpa [parent, hmod] using hpar
          by_cases hpair : (cur, sib) = (honestNode lvl (2 * (idx / 2)), honestNode lvl (2 * (idx / 2) + 1))
          · rcases Prod.mk.inj hpair with ⟨hcur, hsib⟩
            rw [hleft] at hcur
            rw [hright] at hsib
            refine Or.inl ⟨hcur, fun i => ?_⟩
            refine Fin.cases ?_ ?_ i
            · simpa [honestSibling, hmod, sib] using hsib
            · intro j
              have hj := htail j
              have hdivj : (idx / 2) / 2 ^ j.val = idx / 2 ^ (j.val + 1) := by
                rw [Nat.div_div_eq_div_mul, pow_succ']
              simpa [honestSibling, hdivj, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hj
          · exact Or.inr ⟨0, idx / 2, cur, sib, Nat.succ_pos h, by simpa using hpair, by simpa using hpar'⟩
        · have hleft : 2 * (idx / 2) = idx - 1 := by omega
          have hright : 2 * (idx / 2) + 1 = idx := by omega
          have hpar' : nodeHash lvl (idx / 2) sib cur = honestNode (lvl + 1) (idx / 2) := by
            simpa [parent, hmod] using hpar
          by_cases hpair : (sib, cur) = (honestNode lvl (2 * (idx / 2)), honestNode lvl (2 * (idx / 2) + 1))
          · rcases Prod.mk.inj hpair with ⟨hsib, hcur⟩
            rw [hleft] at hsib
            rw [hright] at hcur
            refine Or.inl ⟨hcur, fun i => ?_⟩
            refine Fin.cases ?_ ?_ i
            · simpa [honestSibling, hmod, sib] using hsib
            · intro j
              have hj := htail j
              have hdivj : (idx / 2) / 2 ^ j.val = idx / 2 ^ (j.val + 1) := by
                rw [Nat.div_div_eq_div_mul, pow_succ']
              simpa [honestSibling, hdivj, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hj
          · exact Or.inr ⟨0, idx / 2, sib, cur, Nat.succ_pos h, by simpa using hpair, by simpa using hpar'⟩
      · refine Or.inr ⟨step + 1, pidx, l, r, Nat.succ_lt_succ hlt, ?_, ?_⟩
        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hne
        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using heq

/-! ### 2. Abstract Wave 2 Hypertree + WOTS+C + FORS Scheme Model -/

/-- Wave 2 bottom-to-top XMSS layer heights: `(9, 9, 9, 9, 8)` summing to `44` bits. -/
def layerHeight : Fin 5 → Nat
  | ⟨0, _⟩ => 9
  | ⟨1, _⟩ => 9
  | ⟨2, _⟩ => 9
  | ⟨3, _⟩ => 9
  | ⟨4, _⟩ => 8

theorem sum_layerHeight : ∑ L : Fin 5, layerHeight L = 44 := by decide

/-- Structured Wave 2 signature (abstracted from concrete wire encoding via bijection). -/
structure ParsedSig where
  R : BitVec 136
  powCtr : BitVec 32
  forsSk : Fin 8 → BitVec 128
  forsAuth : (t : Fin 8) → Fin 14 → BitVec 128
  wotsCtr : Fin 5 → BitVec 24
  wotsSig : Fin 5 → Fin 20 → BitVec 128
  htAuth : (L : Fin 5) → Fin (layerHeight L) → BitVec 128

/-- Address decomposition of a 44-bit position into `(tree_L, leaf_L)` at each of the 5 layers.
Layer `4` always has `tree_4 = 0` (the unique top tree of height 8). -/
structure PosLayout where
  treeOf : (L : Fin 5) → Pos → Nat
  leafOf : (L : Fin 5) → Pos → Nat
  top_tree_zero : ∀ p : Pos, treeOf ⟨4, by decide⟩ p = 0
  leaf_lt : ∀ (L : Fin 5) (p : Pos), leafOf L p < 2 ^ layerHeight L
  /-- Child tree at layer `L` is uniquely determined by `(tree_{L+1}, leaf_{L+1})`. -/
  child_eq : ∀ (L : Fin 4) (p : Pos),
    treeOf ⟨L.val, by omega⟩ p =
      treeOf ⟨L.val + 1, by omega⟩ p * 2 ^ layerHeight ⟨L.val + 1, by omega⟩ +
        leafOf ⟨L.val + 1, by omega⟩ p

/-- Complete fixed-oracle evaluation model of Wave 2 (honest circuit + verifier functions). -/
structure Wave2Model where
  layout : PosLayout
  -- Hash evaluations under a fixed oracle `H`
  hmsg : BitVec 136 → PublicKey → Message → BitVec 32 → BitVec 256
  splitHmsg : BitVec 256 ≃ BitVec 24 × Pos × ForsIdx × BitVec 76
  digestC : (L : Fin 5) → Nat → Nat → BitVec 128 → BitVec 24 → BitVec 256
  splitDigestC : BitVec 256 ≃ BitVec 8 × (Fin 20 → BitVec 6) × BitVec 128
  chainHash : (L : Fin 5) → Nat → Nat → Fin 20 → Nat → BitVec 128 → BitVec 128
  wotsPkHash : (L : Fin 5) → Nat → Nat → (Fin 20 → BitVec 128) → BitVec 128
  xmssNodeHash : (L : Fin 5) → Nat → Nat → Nat → BitVec 128 → BitVec 128 → BitVec 128
  forsLeafHash : Pos → Fin 8 → BitVec 14 → BitVec 128 → BitVec 128
  forsNodeHash : Pos → Fin 8 → Nat → Nat → BitVec 128 → BitVec 128 → BitVec 128
  forsRootHash : Pos → (Fin 8 → BitVec 128) → BitVec 128
  -- Honest node values in the circuit defined by `(sk, H)`
  honestChain : (L : Fin 5) → Nat → Nat → Fin 20 → Nat → BitVec 128
  honestChain_step : ∀ L tree leaf i s,
    honestChain L tree leaf i (s + 1) = chainHash L tree leaf i s (honestChain L tree leaf i s)
  honestWotsPk : (L : Fin 5) → Nat → Nat → BitVec 128
  honestWotsPk_eq : ∀ L tree leaf,
    honestWotsPk L tree leaf = wotsPkHash L tree leaf (fun i => honestChain L tree leaf i 63)
  honestXmssNode : (L : Fin 5) → Nat → Nat → Nat → BitVec 128
  honestXmssNode_leaf : ∀ L tree leaf,
    honestXmssNode L tree 0 leaf = honestWotsPk L tree leaf
  honestXmssNode_step : ∀ L tree lvl pidx,
    honestXmssNode L tree (lvl + 1) pidx =
      xmssNodeHash L tree lvl pidx
        (honestXmssNode L tree lvl (2 * pidx))
        (honestXmssNode L tree lvl (2 * pidx + 1))
  honestForsSk : Pos → Fin 8 → BitVec 14 → BitVec 128
  honestForsNode : Pos → Fin 8 → Nat → Nat → BitVec 128
  honestForsNode_leaf : ∀ p t idx,
    honestForsNode p t 0 idx.toNat = forsLeafHash p t idx (honestForsSk p t idx)
  honestForsNode_step : ∀ p t lvl pidx,
    honestForsNode p t (lvl + 1) pidx =
      forsNodeHash p t lvl pidx
        (honestForsNode p t lvl (2 * pidx))
        (honestForsNode p t lvl (2 * pidx + 1))
  honestForsRoot : Pos → BitVec 128
  honestForsRoot_eq : ∀ p,
    honestForsRoot p = forsRootHash p (fun t => honestForsNode p t 14 0)

namespace Wave2Model
variable (M : Wave2Model)

/-- Honest XMSS root of tree `(L, tree)`. -/
def honestXmssRoot (L : Fin 5) (tree : Nat) : BitVec 128 :=
  M.honestXmssNode L tree (layerHeight L) 0

/-- Public key = honest root of the top tree `(L = 4, tree = 0)`. -/
def honestPk : PublicKey := M.honestXmssRoot ⟨4, by decide⟩ 0

/-- Honest child root signed by WOTS+C instance `(L, tree, leaf)` at position `p`. -/
def honestChildRoot (L : Fin 5) (p : Pos) : BitVec 128 :=
  match L with
  | ⟨0, _⟩ => M.honestForsRoot p
  | ⟨L' + 1, hL⟩ => M.honestXmssRoot ⟨L', by omega⟩ (M.layout.treeOf ⟨L', by omega⟩ p)

/-- Parsed `(b0, digits)` of a `digestC` call. -/
def wotsB0 (L : Fin 5) (tree leaf : Nat) (msgRoot : BitVec 128) (ctr : BitVec 24) : BitVec 8 :=
  (M.splitDigestC (M.digestC L tree leaf msgRoot ctr)).1

def wotsDigits (L : Fin 5) (tree leaf : Nat) (msgRoot : BitVec 128) (ctr : BitVec 24) :
    Fin 20 → BitVec 6 :=
  (M.splitDigestC (M.digestC L tree leaf msgRoot ctr)).2.1

def wotsDigestValid (L : Fin 5) (tree leaf : Nat) (msgRoot : BitVec 128) (ctr : BitVec 24) : Prop :=
  M.wotsB0 L tree leaf msgRoot ctr = 0 ∧
  (∑ i : Fin 20, (M.wotsDigits L tree leaf msgRoot ctr i).toNat) = 660

/-- Reconstruct WOTS+C public key from forged `(msgRoot, ctr, wotsSig)`. -/
def verifyWotsPk (L : Fin 5) (tree leaf : Nat) (msgRoot : BitVec 128)
    (ctr : BitVec 24) (wsig : Fin 20 → BitVec 128) : BitVec 128 :=
  let d := M.wotsDigits L tree leaf msgRoot ctr
  M.wotsPkHash L tree leaf fun i =>
    chainClimb (M.chainHash L tree leaf i) (d i).toNat (63 - (d i).toNat) (wsig i)

/-- Reconstruct XMSS root at layer `L` from forged `(msgRoot, ctr, wotsSig, auth)`. -/
def verifyXmssRoot (L : Fin 5) (tree leaf : Nat) (msgRoot : BitVec 128)
    (ctr : BitVec 24) (wsig : Fin 20 → BitVec 128) (auth : Fin (layerHeight L) → BitVec 128) :
    BitVec 128 :=
  merkleClimb (M.xmssNodeHash L tree) (layerHeight L) 0 leaf auth
    (M.verifyWotsPk L tree leaf msgRoot ctr wsig)

/-- Reconstruct FORS root from forged `(pos, idx, forsSk, forsAuth)`. -/
def verifyForsRoot (pos : Pos) (idx : ForsIdx)
    (fsk : Fin 8 → BitVec 128) (fauth : (t : Fin 8) → Fin 14 → BitVec 128) : BitVec 128 :=
  M.forsRootHash pos fun t =>
    merkleClimb (M.forsNodeHash pos t) 14 0 (idx t).toNat (fauth t)
      (M.forsLeafHash pos t (idx t) (fsk t))

/-- Root carried into layer `L` during verification of `sig` at `(pos, idx)`. -/
def verifyLayerInput (M : Wave2Model) (pos : Pos) (idx : ForsIdx) (sig : ParsedSig) : (L : Fin 5) → BitVec 128
  | ⟨0, _⟩ => M.verifyForsRoot pos idx sig.forsSk sig.forsAuth
  | ⟨L' + 1, hL⟩ =>
      let prev : Fin 5 := ⟨L', by omega⟩
      M.verifyXmssRoot prev (M.layout.treeOf prev pos) (M.layout.leafOf prev pos)
        (verifyLayerInput M pos idx sig prev) (sig.wotsCtr prev) (sig.wotsSig prev) (sig.htAuth prev)

/-- Full verification acceptance predicate on `(m, pk, sig)`. -/
def VerifyAccepts (m : Message) (pk : PublicKey) (sig : ParsedSig) : Prop :=
  let h := M.splitHmsg (M.hmsg sig.R pk m sig.powCtr)
  let powBits := h.1
  let pos := h.2.1
  let idx := h.2.2.1
  powOk powBits = true ∧
  (∀ L : Fin 5,
    M.wotsDigestValid L (M.layout.treeOf L pos) (M.layout.leafOf L pos)
      (M.verifyLayerInput pos idx sig L) (sig.wotsCtr L)) ∧
  M.verifyXmssRoot ⟨4, by decide⟩ (M.layout.treeOf ⟨4, by decide⟩ pos) (M.layout.leafOf ⟨4, by decide⟩ pos)
    (M.verifyLayerInput pos idx sig ⟨4, by decide⟩) (sig.wotsCtr ⟨4, by decide⟩)
    (sig.wotsSig ⟨4, by decide⟩) (sig.htAuth ⟨4, by decide⟩) = pk

/-! ### 3. Honest Signing Log State and Bad Events -/

/-- Record of an honest WOTS+C signature produced at instance `(L, tree, leaf)`. -/
structure HonestWotsRecord where
  ctr : BitVec 24
  digits : Fin 20 → BitVec 6
  valid : (∑ i : Fin 20, (digits i).toNat) = 660

/-- What an honest signing log discloses:
- `signedWots L tree leaf`: `some rec` if WOTS instance `(L, tree, leaf)` was signed honestly
  (always signing `honestChildRoot` with `rec.ctr` and `rec.digits`).
- `signedRows`: all `(m, R, powCtr, pos, idx)` tuples produced by honest `Sign` calls. -/
structure HonestLog (M : Wave2Model) where
  signedWots : (L : Fin 5) → Nat → Nat → Option HonestWotsRecord
  signedEntries : List (Message × BitVec 136 × BitVec 32 × Pos × ForsIdx)
  /-- Every signed entry's position uses a signed WOTS instance at every layer `L`. -/
  entry_wots_signed : ∀ e ∈ signedEntries, ∀ L : Fin 5,
    (signedWots L (M.layout.treeOf L e.2.2.2.1) (M.layout.leafOf L e.2.2.2.1)).isSome
  /-- For every signed WOTS instance at `p`, `rec.digits` is the honest digest of `(honestChildRoot, rec.ctr)`. -/
  wots_digits_eq : ∀ L p rec,
    signedWots L (M.layout.treeOf L p) (M.layout.leafOf L p) = some rec →
    M.wotsDigits L (M.layout.treeOf L p) (M.layout.leafOf L p) (M.honestChildRoot L p) rec.ctr = rec.digits

/-- Extract the `DigestTape` (`List (Pos × ForsIdx)`) from an `HonestLog`. -/
def HonestLog.tape {M : Wave2Model} (hl : HonestLog M) : DigestTape :=
  hl.signedEntries.map fun e => (e.2.2.2.1, e.2.2.2.2)

/-- Complete catalogue of non-`H_msg` cryptographic bad events triggered by a forged verification trace. -/
inductive ForgeryBadEvent (hl : HonestLog M) : Prop where
  | xmssNodeCollision (L : Fin 5) (tree : Nat) :
      MerkleCollision (M.xmssNodeHash L tree) (M.honestXmssNode L tree) 0 (layerHeight L) →
      ForgeryBadEvent hl
  | wotsPkCollision (L : Fin 5) (tree leaf : Nat) (eps : Fin 20 → BitVec 128) :
      eps ≠ (fun i => M.honestChain L tree leaf i 63) →
      M.wotsPkHash L tree leaf eps = M.honestWotsPk L tree leaf →
      ForgeryBadEvent hl
  | chainCollision (L : Fin 5) (tree leaf : Nat) (i : Fin 20) (lo : Nat) :
      ChainCollision (M.chainHash L tree leaf i) (M.honestChain L tree leaf i) lo 63 →
      ForgeryBadEvent hl
  | hiddenChainGuess (L : Fin 5) (tree leaf : Nat) (i : Fin 20) (step : Nat) (val : BitVec 128) :
      step < 63 →
      val = M.honestChain L tree leaf i step →
      (∀ rec, hl.signedWots L tree leaf = some rec → step < (rec.digits i).toNat) →
      ForgeryBadEvent hl
  | digestCCollision (L : Fin 5) (tree leaf : Nat) (honestChild : BitVec 128)
      (rec : HonestWotsRecord) (msgRoot : BitVec 128) (ctr : BitVec 24) :
      hl.signedWots L tree leaf = some rec →
      (msgRoot, ctr) ≠ (honestChild, rec.ctr) →
      M.wotsB0 L tree leaf msgRoot ctr = 0 →
      M.wotsDigits L tree leaf msgRoot ctr = rec.digits →
      ForgeryBadEvent hl
  | forsRootCollision (pos : Pos) (roots : Fin 8 → BitVec 128) :
      roots ≠ (fun t => M.honestForsNode pos t 14 0) →
      M.forsRootHash pos roots = M.honestForsRoot pos →
      ForgeryBadEvent hl
  | forsNodeCollision (pos : Pos) (t : Fin 8) :
      MerkleCollision (M.forsNodeHash pos t) (M.honestForsNode pos t) 0 14 →
      ForgeryBadEvent hl
  | forsLeafCollision (pos : Pos) (t : Fin 8) (idx : BitVec 14) (sk' : BitVec 128) :
      sk' ≠ M.honestForsSk pos t idx →
      M.forsLeafHash pos t idx sk' = M.honestForsNode pos t 0 idx.toNat →
      ForgeryBadEvent hl
  | hiddenForsSkGuess (pos : Pos) (t : Fin 8) (idx : BitVec 14) (sk' : BitVec 128) :
      sk' = M.honestForsSk pos t idx →
      (¬ ∃ row ∈ hl.tape, row.1 = pos ∧ row.2 t = idx) →
      ForgeryBadEvent hl

/-! ### 4. Layer-by-Layer Top-Down Classification Theorems -/

/-- Soundness of one XMSS + WOTS+C layer: matching the honest XMSS root implies either a
`ForgeryBadEvent` or that the WOTS instance was signed honestly AND the forged layer slice
`(msgRoot, wotsCtr, wotsSig, auth)` is bit-for-bit identical to the honest slice. -/
theorem xmssLayer_forgery_cases (hl : HonestLog M) (L : Fin 5) (p : Pos)
    (msgRoot : BitVec 128) (ctr : BitVec 24)
    (wsig : Fin 20 → BitVec 128) (auth : Fin (layerHeight L) → BitVec 128)
    (hvalid : M.wotsDigestValid L (M.layout.treeOf L p) (M.layout.leafOf L p) msgRoot ctr)
    (hroot : M.verifyXmssRoot L (M.layout.treeOf L p) (M.layout.leafOf L p) msgRoot ctr wsig auth =
      M.honestXmssRoot L (M.layout.treeOf L p)) :
    ForgeryBadEvent M hl ∨
    (∃ rec, hl.signedWots L (M.layout.treeOf L p) (M.layout.leafOf L p) = some rec ∧
      msgRoot = M.honestChildRoot L p ∧
      ctr = rec.ctr ∧
      (∀ i : Fin 20, wsig i = M.honestChain L (M.layout.treeOf L p) (M.layout.leafOf L p) i (rec.digits i).toNat) ∧
      (∀ i : Fin (layerHeight L),
        auth i = honestSibling (M.honestXmssNode L (M.layout.treeOf L p)) 0 (M.layout.leafOf L p) i.val)) := by
  set tree := M.layout.treeOf L p
  set leaf := M.layout.leafOf L p
  have hdiv : leaf / 2 ^ layerHeight L = 0 := Nat.div_eq_of_lt (M.layout.leaf_lt L p)
  have hroot' : merkleClimb (M.xmssNodeHash L tree) (layerHeight L) 0 leaf auth
      (M.verifyWotsPk L tree leaf msgRoot ctr wsig) =
      M.honestXmssNode L tree (0 + layerHeight L) (leaf / 2 ^ layerHeight L) := by
    simpa [verifyXmssRoot, honestXmssRoot, hdiv] using hroot
  rcases merkleClimb_eq_target_cases (M.xmssNodeHash L tree) (M.honestXmssNode L tree)
      (M.honestXmssNode_step L tree) (layerHeight L) 0 leaf auth
      (M.verifyWotsPk L tree leaf msgRoot ctr wsig) hroot' with
    ⟨hwpk, hauth⟩ | hcoll
  · rw [M.honestXmssNode_leaf] at hwpk
    let d' := M.wotsDigits L tree leaf msgRoot ctr
    let eps : Fin 20 → BitVec 128 := fun i =>
      chainClimb (M.chainHash L tree leaf i) (d' i).toNat (63 - (d' i).toNat) (wsig i)
    by_cases heps : eps = fun i => M.honestChain L tree leaf i 63
    · have hend : ∀ i : Fin 20,
          chainClimb (M.chainHash L tree leaf i) (d' i).toNat (63 - (d' i).toNat) (wsig i) =
          M.honestChain L tree leaf i 63 := fun i => congrFun heps i
      cases hsw : hl.signedWots L tree leaf with
      | none =>
          rcases wotsC_unsigned_cases (M.chainHash L tree leaf) (M.honestChain L tree leaf)
              (M.honestChain_step L tree leaf) d' wsig hvalid.2 hend with
            ⟨i, hcc⟩ | ⟨i, hlt, heq⟩
          · exact Or.inl (.chainCollision L tree leaf i (d' i).toNat hcc)
          · exact Or.inl (.hiddenChainGuess L tree leaf i (d' i).toNat (wsig i) hlt heq (by simp [hsw]))
      | some rec =>
          rcases wotsC_signed_cases (M.chainHash L tree leaf) (M.honestChain L tree leaf)
              (M.honestChain_step L tree leaf) rec.digits d' wsig rec.valid hvalid.2 hend with
            ⟨hd_eq, hwsig_eq⟩ | ⟨i, hcc⟩ | ⟨i, hlt, heq⟩
          · by_cases hpair : (msgRoot, ctr) = (M.honestChildRoot L p, rec.ctr)
            · rcases Prod.mk.inj hpair with ⟨hmr, hctr⟩
              exact Or.inr ⟨rec, rfl, hmr, hctr, hwsig_eq, hauth⟩
            · exact Or.inl (.digestCCollision L tree leaf (M.honestChildRoot L p) rec msgRoot ctr
                hsw hpair hvalid.1 hd_eq)
          · exact Or.inl (.chainCollision L tree leaf i (d' i).toNat hcc)
          · have hlt63 : (d' i).toNat < 63 := by have := (rec.digits i).isLt; omega
            exact Or.inl (.hiddenChainGuess L tree leaf i (d' i).toNat (wsig i) hlt63 heq
              (fun rec' hrec' => by rw [hsw] at hrec'; cases hrec'; exact hlt))
    · exact Or.inl (.wotsPkCollision L tree leaf eps heps hwpk)
  · exact Or.inl (.xmssNodeCollision L tree hcoll)

/-- Exact honest layer slice match for layer `L` at position `p`. -/
def HonestLayerMatch (hl : HonestLog M) (p : Pos) (sig : ParsedSig) (L : Fin 5) : Prop :=
  ∃ rec, hl.signedWots L (M.layout.treeOf L p) (M.layout.leafOf L p) = some rec ∧
    sig.wotsCtr L = rec.ctr ∧
    (∀ i : Fin 20, sig.wotsSig L i = M.honestChain L (M.layout.treeOf L p) (M.layout.leafOf L p) i (rec.digits i).toNat) ∧
    (∀ i : Fin (layerHeight L),
      sig.htAuth L i = honestSibling (M.honestXmssNode L (M.layout.treeOf L p)) 0 (M.layout.leafOf L p) i.val)

/-- Full 5-layer top-down hypertree classification (`L = 4 → 3 → 2 → 1 → 0`). -/
theorem hypertree_forgery_cases (hl : HonestLog M) (p : Pos) (idx : ForsIdx) (sig : ParsedSig)
    (hvalid : ∀ L : Fin 5,
      M.wotsDigestValid L (M.layout.treeOf L p) (M.layout.leafOf L p)
        (M.verifyLayerInput p idx sig L) (sig.wotsCtr L))
    (htop : M.verifyXmssRoot ⟨4, by decide⟩ (M.layout.treeOf ⟨4, by decide⟩ p) (M.layout.leafOf ⟨4, by decide⟩ p)
      (M.verifyLayerInput p idx sig ⟨4, by decide⟩) (sig.wotsCtr ⟨4, by decide⟩)
      (sig.wotsSig ⟨4, by decide⟩) (sig.htAuth ⟨4, by decide⟩) = M.honestPk) :
    ForgeryBadEvent M hl ∨
    (M.verifyForsRoot p idx sig.forsSk sig.forsAuth = M.honestForsRoot p ∧
      ∀ L : Fin 5, M.HonestLayerMatch hl p sig L) := by
  have htop' : M.verifyXmssRoot ⟨4, by decide⟩ (M.layout.treeOf ⟨4, by decide⟩ p) (M.layout.leafOf ⟨4, by decide⟩ p)
      (M.verifyLayerInput p idx sig ⟨4, by decide⟩) (sig.wotsCtr ⟨4, by decide⟩)
      (sig.wotsSig ⟨4, by decide⟩) (sig.htAuth ⟨4, by decide⟩) =
      M.honestXmssRoot ⟨4, by decide⟩ (M.layout.treeOf ⟨4, by decide⟩ p) := by
    exact htop.trans (congrArg (M.honestXmssRoot ⟨4, by decide⟩) (M.layout.top_tree_zero p).symm)
  -- Step L = 4
  rcases M.xmssLayer_forgery_cases hl ⟨4, by decide⟩ p
      (M.verifyLayerInput p idx sig ⟨4, by decide⟩) (sig.wotsCtr ⟨4, by decide⟩)
      (sig.wotsSig ⟨4, by decide⟩) (sig.htAuth ⟨4, by decide⟩)
      (hvalid ⟨4, by decide⟩) htop' with hbad | ⟨r4, hs4, hr3, hc4, hw4, ha4⟩
  · exact Or.inl hbad
  rw [verifyLayerInput, honestChildRoot] at hr3
  -- Step L = 3
  rcases M.xmssLayer_forgery_cases hl ⟨3, by decide⟩ p
      (M.verifyLayerInput p idx sig ⟨3, by decide⟩) (sig.wotsCtr ⟨3, by decide⟩)
      (sig.wotsSig ⟨3, by decide⟩) (sig.htAuth ⟨3, by decide⟩)
      (hvalid ⟨3, by decide⟩) hr3 with hbad | ⟨r3, hs3, hr2, hc3, hw3, ha3⟩
  · exact Or.inl hbad
  rw [verifyLayerInput, honestChildRoot] at hr2
  -- Step L = 2
  rcases M.xmssLayer_forgery_cases hl ⟨2, by decide⟩ p
      (M.verifyLayerInput p idx sig ⟨2, by decide⟩) (sig.wotsCtr ⟨2, by decide⟩)
      (sig.wotsSig ⟨2, by decide⟩) (sig.htAuth ⟨2, by decide⟩)
      (hvalid ⟨2, by decide⟩) hr2 with hbad | ⟨r2, hs2, hr1, hc2, hw2, ha2⟩
  · exact Or.inl hbad
  rw [verifyLayerInput, honestChildRoot] at hr1
  -- Step L = 1
  rcases M.xmssLayer_forgery_cases hl ⟨1, by decide⟩ p
      (M.verifyLayerInput p idx sig ⟨1, by decide⟩) (sig.wotsCtr ⟨1, by decide⟩)
      (sig.wotsSig ⟨1, by decide⟩) (sig.htAuth ⟨1, by decide⟩)
      (hvalid ⟨1, by decide⟩) hr1 with hbad | ⟨r1, hs1, hr0, hc1, hw1, ha1⟩
  · exact Or.inl hbad
  rw [verifyLayerInput, honestChildRoot] at hr0
  -- Step L = 0
  rcases M.xmssLayer_forgery_cases hl ⟨0, by decide⟩ p
      (M.verifyLayerInput p idx sig ⟨0, by decide⟩) (sig.wotsCtr ⟨0, by decide⟩)
      (sig.wotsSig ⟨0, by decide⟩) (sig.htAuth ⟨0, by decide⟩)
      (hvalid ⟨0, by decide⟩) hr0 with hbad | ⟨r0, hs0, hfors, hc0, hw0, ha0⟩
  · exact Or.inl hbad
  rw [verifyLayerInput, honestChildRoot] at hfors
  refine Or.inr ⟨hfors, fun L => ?_⟩
  fin_cases L
  · exact ⟨r0, hs0, hc0, hw0, ha0⟩
  · exact ⟨r1, hs1, hc1, hw1, ha1⟩
  · exact ⟨r2, hs2, hc2, hw2, ha2⟩
  · exact ⟨r3, hs3, hc3, hw3, ha3⟩
  · exact ⟨r4, hs4, hc4, hw4, ha4⟩

/-- Exact honest FORS signature match at `(p, idx)`. -/
def HonestForsMatch (p : Pos) (idx : ForsIdx) (sig : ParsedSig) : Prop :=
  (∀ t : Fin 8, sig.forsSk t = M.honestForsSk p t (idx t)) ∧
  (∀ t : Fin 8, ∀ i : Fin 14, sig.forsAuth t i = honestSibling (M.honestForsNode p t) 0 (idx t).toNat i.val)

/-- Soundness of FORS `(k = 8, a = 14)`: matching `honestForsRoot p` implies either a
`ForgeryBadEvent` or exact FORS signature match AND full 8-tree `FtsCoverage.covered`. -/
theorem fors_forgery_cases (hl : HonestLog M) (p : Pos) (idx : ForsIdx) (sig : ParsedSig)
    (hfors : M.verifyForsRoot p idx sig.forsSk sig.forsAuth = M.honestForsRoot p) :
    ForgeryBadEvent M hl ∨ (M.HonestForsMatch p idx sig ∧ covered hl.tape p idx) := by
  let roots : Fin 8 → BitVec 128 := fun t =>
    merkleClimb (M.forsNodeHash p t) 14 0 (idx t).toNat (sig.forsAuth t)
      (M.forsLeafHash p t (idx t) (sig.forsSk t))
  by_cases hroots : roots = fun t => M.honestForsNode p t 14 0
  · -- Check each of the 8 FORS trees.
    have htree : ∀ t : Fin 8,
        ForgeryBadEvent M hl ∨
        (sig.forsSk t = M.honestForsSk p t (idx t) ∧
          (∀ i : Fin 14, sig.forsAuth t i = honestSibling (M.honestForsNode p t) 0 (idx t).toNat i.val) ∧
          ∃ row ∈ hl.tape, row.1 = p ∧ row.2 t = idx t) := by
      intro t
      have hrt : roots t = M.honestForsNode p t 14 0 := congrFun hroots t
      have hdiv : (idx t).toNat / 2 ^ 14 = 0 := Nat.div_eq_of_lt (idx t).isLt
      have hrt' : merkleClimb (M.forsNodeHash p t) 14 0 (idx t).toNat (sig.forsAuth t)
          (M.forsLeafHash p t (idx t) (sig.forsSk t)) =
          M.honestForsNode p t (0 + 14) ((idx t).toNat / 2 ^ 14) := by
        rw [Nat.zero_add, hdiv]
        exact hrt
      rcases merkleClimb_eq_target_cases (M.forsNodeHash p t) (M.honestForsNode p t)
          (M.honestForsNode_step p t) 14 0 (idx t).toNat (sig.forsAuth t)
          (M.forsLeafHash p t (idx t) (sig.forsSk t)) hrt' with
        ⟨hleaf, hauth⟩ | hcoll
      · by_cases hsk : sig.forsSk t = M.honestForsSk p t (idx t)
        · by_cases hrev : ∃ row ∈ hl.tape, row.1 = p ∧ row.2 t = idx t
          · exact Or.inr ⟨hsk, hauth, hrev⟩
          · exact Or.inl (.hiddenForsSkGuess p t (idx t) (sig.forsSk t) hsk hrev)
        · exact Or.inl (.forsLeafCollision p t (idx t) (sig.forsSk t) hsk hleaf)
      · exact Or.inl (.forsNodeCollision p t hcoll)
    by_cases hany : ∃ t : Fin 8, ForgeryBadEvent M hl
    · obtain ⟨_, hbad⟩ := hany
      exact Or.inl hbad
    · push Not at hany
      have hall : ∀ t : Fin 8,
          sig.forsSk t = M.honestForsSk p t (idx t) ∧
          (∀ i : Fin 14, sig.forsAuth t i = honestSibling (M.honestForsNode p t) 0 (idx t).toNat i.val) ∧
          ∃ row ∈ hl.tape, row.1 = p ∧ row.2 t = idx t := fun t =>
        (htree t).resolve_left (hany t)
      refine Or.inr ⟨⟨fun t => (hall t).1, fun t => (hall t).2.1⟩, fun t => ?_⟩
      obtain ⟨row, hrow, hp, hi⟩ := (hall t).2.2
      exact ⟨row, hrow, hp, congrArg (effIdx t) hi⟩
  · exact Or.inl (.forsRootCollision p roots hroots hfors)

/-! ### 5. Strong-EUF-CMA Classification Closure -/

/-- Uniqueness of the honest `ParsedSig` determined by `(R, powCtr, pos, idx)` and `hl`. -/
theorem parsedSig_eq_of_honestMatch (hl : HonestLog M) (p : Pos) (idx : ForsIdx)
    (sig₁ sig₂ : ParsedSig)
    (hR : sig₁.R = sig₂.R) (hpow : sig₁.powCtr = sig₂.powCtr)
    (hf1 : M.HonestForsMatch p idx sig₁) (hf2 : M.HonestForsMatch p idx sig₂)
    (ht1 : ∀ L : Fin 5, M.HonestLayerMatch hl p sig₁ L)
    (ht2 : ∀ L : Fin 5, M.HonestLayerMatch hl p sig₂ L) :
    sig₁ = sig₂ := by
  cases sig₁; cases sig₂
  simp only [ParsedSig.mk.injEq] at hR hpow ⊢
  refine ⟨hR, hpow, ?_, ?_, ?_, ?_, ?_⟩
  · funext t; exact (hf1.1 t).trans (hf2.1 t).symm
  · funext t i; exact (hf1.2 t i).trans (hf2.2 t i).symm
  · funext L
    obtain ⟨r1, hs1, hc1, _, _⟩ := ht1 L
    obtain ⟨r2, hs2, hc2, _, _⟩ := ht2 L
    rw [hs1] at hs2; cases hs2
    exact hc1.trans hc2.symm
  · funext L i
    obtain ⟨r1, hs1, _, hw1, _⟩ := ht1 L
    obtain ⟨r2, hs2, _, hw2, _⟩ := ht2 L
    rw [hs1] at hs2; cases hs2
    exact (hw1 i).trans (hw2 i).symm
  · funext L i
    obtain ⟨r1, hs1, _, _, ha1⟩ := ht1 L
    obtain ⟨r2, hs2, _, _, ha2⟩ := ht2 L
    exact (ha1 i).trans (ha2 i).symm

/-- **Main Strong-EUF-CMA Classification Theorem.**
Suppose `sig*` verifies under `(m*, M.honestPk)`, and `(m*, sig*)` is fresh with respect
to every logged honest signature (including a second valid signature on an already-signed
message `m*`!). Then EITHER:
1. A non-`H_msg` cryptographic bad event (`ForgeryBadEvent`) occurred, OR
2. The `H_msg` query `(sig*.R, M.honestPk, m*, sig*.powCtr)` is strictly distinct from every
   logged honest `(R_i, M.honestPk, m_i, powCtr_i)` AND its output passes PoW (`< 111`) AND
   its `(pos*, idx*)` is FORS-covered by `hl.tape`! -/
theorem strong_euf_classification (hl : HonestLog M)
    (loggedSig : (Message × BitVec 136 × BitVec 32 × Pos × ForsIdx) → ParsedSig)
    (hlogged_R : ∀ e ∈ hl.signedEntries, (loggedSig e).R = e.2.1)
    (hlogged_pow : ∀ e ∈ hl.signedEntries, (loggedSig e).powCtr = e.2.2.1)
    (hlogged_hmsg : ∀ e ∈ hl.signedEntries,
      let h := M.splitHmsg (M.hmsg e.2.1 M.honestPk e.1 e.2.2.1)
      h.2.1 = e.2.2.2.1 ∧ h.2.2.1 = e.2.2.2.2)
    (hlogged_fors : ∀ e ∈ hl.signedEntries, M.HonestForsMatch e.2.2.2.1 e.2.2.2.2 (loggedSig e))
    (hlogged_ht : ∀ e ∈ hl.signedEntries, ∀ L : Fin 5, M.HonestLayerMatch hl e.2.2.2.1 (loggedSig e) L)
    (mStar : Message) (sigStar : ParsedSig)
    (hacc : M.VerifyAccepts mStar M.honestPk sigStar)
    (hfresh : ∀ e ∈ hl.signedEntries, ¬ (e.1 = mStar ∧ loggedSig e = sigStar)) :
    let h := M.splitHmsg (M.hmsg sigStar.R M.honestPk mStar sigStar.powCtr)
    ForgeryBadEvent M hl ∨
    ((∀ e ∈ hl.signedEntries, (e.1, e.2.1, e.2.2.1) ≠ (mStar, sigStar.R, sigStar.powCtr)) ∧
      powOk h.1 = true ∧ covered hl.tape h.2.1 h.2.2.1) := by
  dsimp only
  obtain ⟨hpow, hvalid, htop⟩ := hacc
  set h := M.splitHmsg (M.hmsg sigStar.R M.honestPk mStar sigStar.powCtr)
  rcases M.hypertree_forgery_cases hl h.2.1 h.2.2.1 sigStar hvalid htop with
    hbad | ⟨hforsRoot, hht⟩
  · exact Or.inl hbad
  · rcases M.fors_forgery_cases hl h.2.1 h.2.2.1 sigStar hforsRoot with
      hbad | ⟨hfors, hcov⟩
    · exact Or.inl hbad
    · refine Or.inr ⟨?_, hpow, hcov⟩
      intro e he htriple
      rcases Prod.mk.inj htriple with ⟨hm, hRpow⟩
      rcases Prod.mk.inj hRpow with ⟨hR, hpowCtr⟩
      have hhm := hlogged_hmsg e he
      have hpos : h.2.1 = e.2.2.2.1 := by
        simpa [h, ← hm, ← hR, ← hpowCtr] using hhm.1
      have hidx : h.2.2.1 = e.2.2.2.2 := by
        simpa [h, ← hm, ← hR, ← hpowCtr] using hhm.2
      have hsigEq : loggedSig e = sigStar := by
        apply M.parsedSig_eq_of_honestMatch hl e.2.2.2.1 e.2.2.2.2 (loggedSig e) sigStar
        · exact (hlogged_R e he).trans hR
        · exact (hlogged_pow e he).trans hpowCtr
        · exact hlogged_fors e he
        · rw [← hpos, ← hidx]; exact hfors
        · exact hlogged_ht e he
        · rw [← hpos]; exact hht
      exact hfresh e he ⟨hm, hsigEq⟩

end Wave2Model

end ShrincsGolfCandidate.W2.Sec.Trace

#print axioms ShrincsGolfCandidate.W2.Sec.Trace.merkleClimb_eq_target_cases
#print axioms ShrincsGolfCandidate.W2.Sec.Trace.Wave2Model.strong_euf_classification
