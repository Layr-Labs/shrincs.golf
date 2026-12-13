import ShrincsGolfCandidate.Match.RedPkEDisc
import ShrincsGolfCandidate.Match.Bind

/-!
# Honest values, strikes with ranges, and one layer (`Bind2Ht.lean`)

`Vals` holds every honest value of a key. `Strike` lists the bad calls; each one names its site on the route of a real position `p`, and nonces and
counters are in range. **The ranges are needed**: nonce `n + 128` is the same hash call as nonce `n` (7-bit field). `layer_back2`: a layer that ends in
the honest top pair (layer 3: in the public key) has a strike, or is what the signer sent.

**The folded leaf.** The last 7 chains of a one-time key **absorb** the others. The first `htL l - 7` chains are ordinary; their ends form `foldM l` pairs (7 or 8; with 15
ends the last pair is an end and 0). The step of an absorbing chain from height `st` hashes the chain value and pair `foldIx l st`: the last step takes
pair 0, the step before it pair 1, and so on, again from 0 after `foldM l` steps. The leaf hash takes the 7 absorbing ends, 2 blocks instead of 6.

**The rule** (`FoldOK`): some absorbing digit is at least `foldM l`. A digit is a number of verifier steps, so that chain hashes every pair.

**Why a lower digit in an absorbing chain does not help a forger.** It starts the chain higher, at a value the forger can compute, but it also hashes
fewer pairs. If all 7 digits were below `foldM l`, some pair would enter no call, and the forger could send any values for its two chains and give them
the digits saved elsewhere. Under the rule one absorbing chain still hashes every pair. Its end is bound by the leaf hash, so each of its steps is the
honest call, and that fixes both ends of every pair. All chains are then bound as in the ordinary leaf: no digit can be above the signed one, and with
the fixed digit sum a lower digit needs a higher one elsewhere.
-/

namespace ShrincsGolfCandidate.S2769.Bind2

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)
open ShrincsGolfCandidate.S2769.Bind (SWords SCtrs Kn lvls sibOf restM topM verifyLayerM_eq decode_spec leafIdx_top leafAt_lt word_back
  auth0Strip_join wotsOK_getD)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order eval_seqM evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Red (Within within_bind within_hQuery within_seqM order_back eval_seqM_range getD_map_range EdgeK GuardK)

/-! ### Values and strikes -/

/-- Honest values of a key. Nothing here says how the signer found them. -/
structure Vals where
  /-- Hypertree: value after `st` steps of chain `c` of leaf `(l, tree, lf)`; node `i` at height `k`; nonce of the node above `(k, 2 i)`. -/
  cv : Nat → Nat → Nat → Nat → Nat → Node
  nd : Nat → Nat → Nat → Nat → Node
  nc : Nat → Nat → Nat → Nat → Nat
  /-- Few-time layer at address `pos`. Value after `st` steps of the chain on node `i` of level `d`, round `r`, owner `o`. Step 0 is the node. -/
  ed : Nat → Nat → Nat → Nat → Nat → Nat → Node
  /-- Guard chain of leaf `x` of owner `o`, before its last step. -/
  gd : Nat → Nat → Nat → Nat → Node
  /-- Node `i` at height `k` of the tree over the round-0 owners, and the nonce of owner root `o`. -/
  tr : Nat → Nat → Nat → Node
  rn : Nat → Nat → Nat
  pk : PublicKey

/-- Guard chain; its end is the leaf node. -/
def Vals.gv (v : Vals) (pos o x st : Nat) : Node := if st = 19 then v.ed pos 14 o 1 x 0 else v.gd pos o x st
/-- The pair that layer `l` signs on the route of `p`. -/
def Vals.msg (v : Vals) (p : HTPos) : Nat → Node × Node
  | 0 => (v.tr p.nat (p.uLog - 1) 0, v.tr p.nat (p.uLog - 1) 1)
  | l + 1 => (v.nd l (htTree l p.nat) (htHeight l - 1) 0, v.nd l (htTree l p.nat) (htHeight l - 1) 1)
/-- The sibling of the signing leaf. -/
def Vals.auth0 (v : Vals) (p : HTPos) (l : Nat) : Node := v.nd l (htTree l p.nat) (shallow l (p.leafAt l)) (leafIdx l (p.leafAt l) ^^^ 1)

/-- Choices signed at position `p` (`histAt` of `CovGame.lean`). -/
def signedAt (sd : List GoodDigest) (p : HTPos) : Set Choice := {c | ⟨p, c⟩ ∈ sd}

/-- `x` is the honest chain value, and the signatures in `sd` make it known. -/
def EOk (v : Vals) (sd : List GoodDigest) (p : HTPos) (r o d i st : Nat) (x : Node) : Prop :=
  x = v.ed p.nat r o d i st ∧ EdgeK p.U (signedAt sd p) r o d i st
/-- The two chain ends on top of owner `o`. -/
def TopOk (v : Vals) (sd : List GoodDigest) (p : HTPos) (r o : Nat) (t : Node × Node) : Prop :=
  EOk v sd p r o 0 0 (cap r 0) t.1 ∧ EOk v sd p r o 0 1 (cap r 0) t.2

/-- Honest ends of the ordinary chains. -/
def lowEnds (v : Vals) (l tree lf : Nat) : List Node := (List.range (foldA l)).map fun c => v.cv l tree lf c (htW l - 1)
/-- Honest ends of the absorbing chains. -/
def highEnds (v : Vals) (l tree lf : Nat) : List Node := (List.range 3).map fun j => v.cv l tree lf (foldA l + j) (htW l - 1)

/-- The circuit coordinate of a verifier merge on the route of a position. -/
def mergeSite (p : HTPos) {r o x : Nat} (hr : r < 14) (ho : o < nOwners p.U r)
    (hx : x < 2 ^ roundL r) : Red.Site :=
  .bgsMerge (Red.posFin p) ⟨r, hr⟩ ⟨o, by
    change o < nOwners (Red.posU p.nat) r
    rw [Red.PkE.posU_nat]
    exact ho⟩ ⟨x, hx⟩

/-- **A strike**: a call of `Q` gives an honest value, but its input is not the honest one, or not known from the signatures. -/
inductive Strike (h : Hash) (v : Vals) (sd : List GoodDigest) (sw : SWords) (sc : SCtrs) (Q : Query → Prop) : Prop
  | chain (l : Nat) (p : HTPos) (c st : Nat) (x : Node) (hl : l < 4) (hc : c < foldA l) (hst : st < htW l - 1)
      (hq : Q (wireF l (htTree l p.nat) (p.leafAt l) c st x))
      (hit : chainNodeOf (h (wireF l (htTree l p.nat) (p.leafAt l) c st x)) = v.cv l (htTree l p.nat) (p.leafAt l) c (st + 1))
      (bad : ¬ (x = v.cv l (htTree l p.nat) (p.leafAt l) c st ∧ Kn sw l (htTree l p.nat) (p.leafAt l) c st))
  /-- Step of an absorbing chain: another value, a value not known, or another pair. A missing end is 0 in every call (`hz`): other bytes there have no
  site, so no price. -/
  | fold (l : Nat) (p : HTPos) (c st : Nat) (x : Node) (t : Node × Node) (hl : l < 4) (ha : foldA l ≤ c) (hc : c < htL l) (hst : st < htW l - 1)
      (hz : foldA l ≤ 2 * foldIx l c st + 1 → t.2 = 0)
      (hq : Q (wireFold l (htTree l p.nat) (p.leafAt l) c st x t))
      (hit : chainNodeOf (h (wireFold l (htTree l p.nat) (p.leafAt l) c st x t)) = v.cv l (htTree l p.nat) (p.leafAt l) c (st + 1))
      (bad : ¬ (x = v.cv l (htTree l p.nat) (p.leafAt l) c st ∧ t = pairOf (lowEnds v l (htTree l p.nat) (p.leafAt l)) (foldIx l c st) ∧
        Kn sw l (htTree l p.nat) (p.leafAt l) c st))
  | leaf (l : Nat) (p : HTPos) (xs : List Node) (hl : l < 4) (hn : xs.length = 3) (hq : Q (wireFoldLeaf l (htTree l p.nat) (p.leafAt l) xs))
      (rep : DBL l = true → Q (wireLeaf2 l (htTree l p.nat) (p.leafAt l) (h (wireFoldLeaf l (htTree l p.nat) (p.leafAt l) xs))))
      (hit : leafVal h l (htTree l p.nat) (p.leafAt l) (h (wireFoldLeaf l (htTree l p.nat) (p.leafAt l) xs)) =
        v.nd l (htTree l p.nat) (shallow l (p.leafAt l)) (leafIdx l (p.leafAt l)))
      (bad : ¬ (xs = highEnds v l (htTree l p.nat) (p.leafAt l) ∧ (sw l (htTree l p.nat) (p.leafAt l)).isSome))
  /-- The node above two leaves, with its nonce. -/
  | low (l : Nat) (p : HTPos) (n : Nat) (a b : Node) (hl : l < 4) (hn : n < 128)
      (hq : Q (wireHN l (htTree l p.nat) (leafIdx l (p.leafAt l) / 2) (shallow l (p.leafAt l)) n a b))
      (hit : merkleNodeOf (h (wireHN l (htTree l p.nat) (leafIdx l (p.leafAt l) / 2) (shallow l (p.leafAt l)) n a b)) =
        v.nd l (htTree l p.nat) (shallow l (p.leafAt l) + 1) (leafIdx l (p.leafAt l) / 2))
      (bad : ¬ (n = v.nc l (htTree l p.nat) (shallow l (p.leafAt l)) (leafIdx l (p.leafAt l) / 2) ∧
        a = v.nd l (htTree l p.nat) (shallow l (p.leafAt l)) (2 * (leafIdx l (p.leafAt l) / 2)) ∧
        b = v.nd l (htTree l p.nat) (shallow l (p.leafAt l)) (2 * (leafIdx l (p.leafAt l) / 2) + 1)))
  /-- Hashed level `j` above it: the children are at height `shallow + 1 + j`, the parent is node `i`. -/
  | node (l : Nat) (p : HTPos) (j k i : Nat) (a b : Node) (hl : l < 4) (hj : j < lvls l (p.leafAt l)) (hk : k = shallow l (p.leafAt l) + 1 + j)
      (hi : i = leafIdx l (p.leafAt l) / 2 ^ (j + 2)) (hq : Q (wireHN l (htTree l p.nat) i k 0 a b))
      (hit : merkleNodeOf (h (wireHN l (htTree l p.nat) i k 0 a b)) = v.nd l (htTree l p.nat) (k + 1) i)
      (bad : ¬ (a = v.nd l (htTree l p.nat) k (2 * i) ∧ b = v.nd l (htTree l p.nat) k (2 * i + 1)))
  | root (p : Node × Node) (hq : Within h Q (pkChainM p))
      (hit : evalWithAnswerFn h (pkChainM p) = v.pk) (bad : ¬ (p.1 = v.nd 3 0 8 0 ∧ p.2 = v.nd 3 0 8 1))
  /-- Another pair or another counter gives the signed word and the carry of the sibling leaf. -/
  | ctr (l : Nat) (p : HTPos) (c : Nat) (m : Node × Node) (hl : l < 4) (hc : c < htMaxCtr l)
      (hq : Q (wireHWots l (htTree l p.nat) (p.leafAt l) c m.1 m.2)) (other : ¬ (c = sc l (htTree l p.nat) (p.leafAt l) ∧ m = v.msg p l))
      (hit : ∃ ds, sw l (htTree l p.nat) (p.leafAt l) = some ds ∧
        decodeHWotsTarget l (auth0Strip l (v.auth0 p l)).2 (h (wireHWots l (htTree l p.nat) (p.leafAt l) c m.1 m.2)) = some ds)
  | guard (p : HTPos) (o i st : Nat) (x : Node) (ho : o < 512) (hi : i < 4) (hst : st < 19) (hq : Q (wireBgsGuard p.nat 14 o 2 i st x))
      (hit : ftsRed 14 2 st (h (wireBgsGuard p.nat 14 o 2 i st x)) = v.gv p.nat o i (st + 1))
      (bad : ¬ (x = v.gv p.nat o i st ∧ GuardK p.U (signedAt sd p) o i st))
  | edge (p : HTPos) (r o d i st : Nat) (x : Node) (hr : r < 15) (ho : o < nOwners p.U r) (hd : d < roundL r) (hi : i < 2 ^ (d + 1)) (hst : st < cap r d)
      (hq : Q (wireBgsGuard p.nat r o d i st x)) (hit : chainNodeOf (h (wireBgsGuard p.nat r o d i st x)) = v.ed p.nat r o d i (st + 1))
      (bad : ¬ EOk v sd p r o d i st x)
  /-- A virtual leaf requires both physical calls on this same candidate pair. -/
  | merge (p : HTPos) (r o x : Nat) (t : Node × Node) (hr : r < 14) (ho : o < nOwners p.U r) (hx : x < 2 ^ roundL r)
      (hq : ∀ q ∈ Red.mergeQueries (mergeSite p hr ho hx) t, Q q)
      (hit : Red.mergeEval h (mergeSite p hr ho hx) t = v.ed p.nat r o (roundL r - 1) x 0)
      (bad : ¬ TopOk v sd p (r + 1) (child r o x) t)
  /-- Node `i` of level `d` inside an owner, from two chain ends of level `d + 1`. -/
  | inner (p : HTPos) (r o d i : Nat) (a b : Node) (hr : r < 15) (ho : o < nOwners p.U r) (hd : d + 1 < roundL r) (hi : i < 2 ^ (d + 1))
      (hq : Q (wireBgsNode p.nat r o (d + 1) i a b)) (hit : chainNodeOf (h (wireBgsNode p.nat r o (d + 1) i a b)) = v.ed p.nat r o d i 0)
      (bad : ¬ (EOk v sd p r o (d + 1) (2 * i) (cap r (d + 1)) a ∧ EOk v sd p r o (d + 1) (2 * i + 1) (cap r (d + 1)) b))
  /-- Root of round-0 owner `o`, with its nonce. -/
  | owner (p : HTPos) (o n : Nat) (t : Node × Node) (ho : o < p.U) (hn : n < 512) (hq : Q (wireRootN p.nat o n t.1 t.2))
      (hit : merkleNodeOf (h (wireRootN p.nat o n t.1 t.2)) = v.tr p.nat 0 o) (bad : ¬ (n = v.rn p.nat o ∧ TopOk v sd p 0 o t))
  /-- Node `i` at height `k + 1` of the tree over the round-0 owners. -/
  | top (p : HTPos) (k i : Nat) (a b : Node) (hk : k + 1 < p.uLog) (hi : i < 2 ^ (p.uLog - 1 - k)) (hq : Q (wireBgsMerkle p.nat k i a b))
      (hit : merkleNodeOf (h (wireBgsMerkle p.nat k i a b)) = v.tr p.nat (k + 1) i) (bad : ¬ (a = v.tr p.nat k (2 * i) ∧ b = v.tr p.nat k (2 * i + 1)))

/-- In the new ranges a call names one nonce node, one nonce and one pair: the honest call of `low` is no strike under another name. -/
theorem low_call {l l' n n' : Nat} {p p' : HTPos} {a b a' b' : Node} (hl : l < 4) (hl' : l' < 4) (hn : n < 128) (hn' : n' < 128)
    (e : wireHN l (htTree l p.nat) (leafIdx l (p.leafAt l) / 2) (shallow l (p.leafAt l)) n a b =
      wireHN l' (htTree l' p'.nat) (leafIdx l' (p'.leafAt l') / 2) (shallow l' (p'.leafAt l')) n' a' b') :
    l = l' ∧ htTree l p.nat = htTree l' p'.nat ∧ leafIdx l (p.leafAt l) / 2 = leafIdx l' (p'.leafAt l') / 2 ∧
      shallow l (p.leafAt l) = shallow l' (p'.leafAt l') ∧ n = n' ∧ a = a' ∧ b = b' := by
  have ht : ∀ l (p : HTPos), htTree l p.nat < 2 ^ 64 := fun l p => by
    have h0 : p.lf0.val < 512 := p.lf0.isLt
    have h1 : p.lf1.val < 1024 := lt_of_lt_of_le p.lf1.isLt (by decide)
    have h2 : p.lf2.val < 512 := p.lf2.isLt
    have h3 : p.lf3.val < 512 := lt_of_lt_of_le p.lf3.isLt (by decide)
    refine (Nat.div_le_self _ _).trans_lt ?_
    show p.lf0.val + p.lf1.val * 2 ^ 9 + p.lf2.val * 2 ^ 19 + p.lf3.val * 2 ^ 28 < 2 ^ 64
    omega
  have hi : ∀ l < 4, ∀ p : HTPos, leafIdx l (p.leafAt l) / 2 < 4096 := fun l hl p => by
    have h1 := leafAt_lt p l hl
    have h2 : htN l ≤ 1024 ∧ htDeep l ≤ 1024 := by interval_cases l <;> decide
    unfold leafIdx; split_ifs <;> omega
  have hs : ∀ l lf, shallow l lf < 32 := fun l lf => by unfold shallow; split_ifs <;> decide
  obtain ⟨-, -, e1, e2, e3, e4, e5, e6⟩ := wireCircuit_inj (b1 := 1) (b2 := 1) (ns1 := [a, b]) (ns2 := [a', b']) (k1 := KIND_H_HT) (k2 := KIND_H_HT) (by decide) (by decide) (by omega) (by omega) (ht l p) (ht l' p') (hi l hl p) (hi l' hl' p')
    (hs _ _) (hs _ _) hn hn' rfl (show 2 ≤ 24 by omega) (show 2 + 2 * 2 ≤ 8 * 1 by omega) e
  exact ⟨e1, e2, e3, e4, e5, (List.cons.inj e6).1, (List.cons.inj (List.cons.inj e6).2).1⟩

/-! ### A matched path, with ranges -/

/-- `Bind.climb_back`, when only the calls on the path are known not to strike. -/
theorem climb_back2 {h : Hash} {Q : Query → Prop} {ask : Nat → Nat → Node → Node → Query} {f : Nat → Nat → Node} (sib : Nat → Node → Node) :
    ∀ n k idx cur, (∀ j < n, ∀ a b, Q (ask (k + j) (idx / 2 ^ (j + 1)) a b) → merkleNodeOf (h (ask (k + j) (idx / 2 ^ (j + 1)) a b)) =
      f (k + j + 1) (idx / 2 ^ (j + 1)) → a = f (k + j) (2 * (idx / 2 ^ (j + 1))) ∧ b = f (k + j) (2 * (idx / 2 ^ (j + 1)) + 1)) →
    Within h Q (climbM ask sib n k idx cur) → evalWithAnswerFn h (climbM ask sib n k idx cur) = f (k + n) (idx / 2 ^ n) →
    cur = f k idx ∧ ∀ j < n, sib (k + j) (f (k + j) (idx / 2 ^ j)) = f (k + j) (idx / 2 ^ j ^^^ 1)
  | 0, k, idx, cur, _, _, e => ⟨by simpa [climbM] using e, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | n + 1, k, idx, cur, hn, hw, e => by
    have e2 : ∀ j, idx / 2 / 2 ^ j = idx / 2 ^ (j + 1) := fun j => by rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [climbM, within_bind, within_hQuery] at hw
    rw [climbM, evalWithAnswerFn_bind] at e
    obtain ⟨h1, h2⟩ := climb_back2 sib n (k + 1) (idx / 2) _ (fun j hj a b => by
      have := hn (j + 1) (by omega) a b
      rwa [← e2 (j + 1), show k + (j + 1) = k + 1 + j by omega] at this) hw.2 (by rw [show k + 1 + n = k + (n + 1) by omega, e2]; exact e)
    have h0 := hn 0 (by omega)
    rw [Nat.add_zero, Nat.zero_add, pow_one] at h0
    obtain ⟨a, b⟩ := h0 _ _ hw.1 h1
    obtain ⟨c, d⟩ := order_back (f := fun i x => x = f k i) a b
    refine ⟨c, fun j hj => ?_⟩
    rcases j with _ | j
    · rw [pow_zero, Nat.div_one, Nat.add_zero, ← c]; exact d
    · have := h2 j (by omega)
      rwa [show k + 1 + j = k + (j + 1) by omega, e2] at this

/-! ### One layer -/

section
variable {h : Hash} {v : Vals} {sd : List GoodDigest} {sw : SWords} {sc : SCtrs} {Q : Query → Prop}

theorem chain_back (hn : ¬ Strike h v sd sw sc Q) {l : Nat} (hl : l < 4) (p : HTPos) {c : Nat} (hc : c < foldA l) : ∀ n st x, st + n = htW l - 1 →
    Within h Q (htChainM l (htTree l p.nat) (p.leafAt l) c st n x) →
    evalWithAnswerFn h (htChainM l (htTree l p.nat) (p.leafAt l) c st n x) = v.cv l (htTree l p.nat) (p.leafAt l) c (htW l - 1) →
    (sw l (htTree l p.nat) (p.leafAt l)).isSome → x = v.cv l (htTree l p.nat) (p.leafAt l) c st ∧ Kn sw l (htTree l p.nat) (p.leafAt l) c st
  | 0, st, x, e, _, ho, hs => by
    obtain rfl : st = htW l - 1 := by omega
    obtain ⟨ds, hds⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨by simpa [htChainM] using ho, ds, hds, Nat.sub_le _ _⟩
  | n + 1, st, x, e, hw, ho, hs => by
    rw [htChainM, within_bind, within_hQuery] at hw
    rw [htChainM, evalWithAnswerFn_bind] at ho
    obtain ⟨a, _⟩ := chain_back hn hl p hc n (st + 1) _ (by omega) hw.2 ho hs
    by_contra hb
    exact hn (.chain l p c st x hl hc (by omega) hw.1 a hb)

theorem pairOf_pad {es : List Node} {p : Nat} (h : es.length ≤ 2 * p + 1) : (pairOf es p).2 = 0 := by
  change es.getD (2 * p + 1) 0 = 0
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

/-- An absorbing chain with an honest end: its sent value is honest and known, and it hashed the honest pair in every step. -/
theorem fold_back (hn : ¬ Strike h v sd sw sc Q) {l : Nat} (hl : l < 4) (p : HTPos) {c : Nat} (ha : foldA l ≤ c) (hc : c < htL l) {es : List Node}
    (hes : es.length = foldA l) :
    ∀ n st x, st + n = htW l - 1 → Within h Q (foldChainM l (htTree l p.nat) (p.leafAt l) c es st n x) →
    evalWithAnswerFn h (foldChainM l (htTree l p.nat) (p.leafAt l) c es st n x) = v.cv l (htTree l p.nat) (p.leafAt l) c (htW l - 1) →
    (sw l (htTree l p.nat) (p.leafAt l)).isSome → (x = v.cv l (htTree l p.nat) (p.leafAt l) c st ∧ Kn sw l (htTree l p.nat) (p.leafAt l) c st) ∧
      ∀ j < n, pairOf es (foldIx l c (st + j)) = pairOf (lowEnds v l (htTree l p.nat) (p.leafAt l)) (foldIx l c (st + j))
  | 0, st, x, e, _, ho, hs => by
    obtain rfl : st = htW l - 1 := by omega
    obtain ⟨ds, hds⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨⟨by simpa [foldChainM] using ho, ds, hds, Nat.sub_le _ _⟩, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | n + 1, st, x, e, hw, ho, hs => by
    rw [foldChainM, within_bind, within_hQuery] at hw
    rw [foldChainM, evalWithAnswerFn_bind] at ho
    obtain ⟨a, b⟩ := fold_back hn hl p ha hc hes n (st + 1) _ (by omega) hw.2 ho hs
    obtain ⟨h1, h2, h3⟩ : _ ∧ _ ∧ _ := by
      by_contra hb
      exact hn (.fold l p c st x _ hl ha hc (by omega) (fun h => pairOf_pad (hes.trans_le h)) hw.1 a.1 hb)
    refine ⟨⟨h1, h3⟩, fun j hj => ?_⟩
    rcases j with _ | j
    · exact h2
    · have := b j (by omega)
      rwa [show st + 1 + j = st + (j + 1) by omega] at this

theorem fold_shape {l : Nat} (hl : l < 4) : foldA l + 3 = htL l ∧ 9 ≤ foldM l ∧ foldA l ≤ 2 * foldM l ∧ foldM l ≤ htW l - 1 := by
  interval_cases l <;> decide

theorem within_leafFinM {Q : Query → Prop} {l tree lf : Nat} {a : BitVec 256} (hw : Within h Q (leafFinM l tree lf a)) :
    DBL l = true → Q (wireLeaf2 l tree lf a) := fun hd => by
  unfold leafFinM at hw; rw [hd, cond_true, within_bind, within_hQuery] at hw; exact hw.1

/-- **The folded leaf read backwards.** The leaf hash gives the honest node, no call strikes, and the word keeps the rule: every sent value is the honest
one, and the signed word makes it known. -/
theorem leaf_back (hn : ¬ Strike h v sd sw sc Q) {l : Nat} (hl : l < 4) (p : HTPos) {ds : List Nat} (hds : ∀ c, ds.getD c 0 ≤ htW l - 1) (hr : FoldOK l ds)
    {x : Nat → Node} (hw : Within h Q (foldLeafM l (htTree l p.nat) (p.leafAt l) ds x))
    (hit : evalWithAnswerFn h (foldLeafM l (htTree l p.nat) (p.leafAt l) ds x) = v.nd l (htTree l p.nat) (shallow l (p.leafAt l)) (leafIdx l (p.leafAt l)))
    {c : Nat} (hc : c < htL l) :
    x c = v.cv l (htTree l p.nat) (p.leafAt l) c (htW l - 1 - ds.getD c 0) ∧ Kn sw l (htTree l p.nat) (p.leafAt l) c (htW l - 1 - ds.getD c 0) := by
  obtain ⟨hA, hM, hAM, -⟩ := fold_shape hl
  rw [foldLeafM, within_bind, within_bind, within_bind, within_hQuery] at hw
  rw [foldLeafM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, eval_leafFinM] at hit
  obtain ⟨w1, w2, w3, w4⟩ := hw
  have e1 : evalWithAnswerFn h (lowM l (htTree l p.nat) (p.leafAt l) ds x) = (List.range (foldA l)).map fun c =>
      evalWithAnswerFn h (htChainM l (htTree l p.nat) (p.leafAt l) c (htW l - 1 - ds.getD c 0) (ds.getD c 0) (x c)) := by rw [lowM, eval_seqM_range]
  generalize hes : evalWithAnswerFn h (lowM l (htTree l p.nat) (p.leafAt l) ds x) = es at *
  have e2 : evalWithAnswerFn h (highM l (htTree l p.nat) (p.leafAt l) ds x es) = (List.range 3).map fun j =>
      evalWithAnswerFn h (foldChainM l (htTree l p.nat) (p.leafAt l) (foldA l + j) es (htW l - 1 - ds.getD (foldA l + j) 0) (ds.getD (foldA l + j) 0)
        (x (foldA l + j))) := by rw [highM, eval_seqM, List.range'_eq_map_range, List.map_map]; rfl
  -- the leaf hash binds the 3 absorbing ends
  obtain ⟨t1, hs⟩ : _ ∧ _ := by
    by_contra hb
    exact hn (.leaf l p _ hl (by rw [e2]; simp) w3 (within_leafFinM w4) hit hb)
  rw [e2, highEnds, List.map_inj_left] at t1
  have high := fun j (hj : j < 3) => fold_back hn hl p (c := foldA l + j) (by omega) (by omega) (by rw [e1]; simp) _ _ _ (Nat.sub_add_cancel (hds _)) (within_seqM w2 j hj)
    (t1 j (List.mem_range.2 hj)) hs
  rcases Nat.lt_or_ge c (foldA l) with hca | hca
  · -- one of the three staggered absorbing chains hashes the pair `q = c / 2`
    have hq : c / 2 < foldM l := by omega
    obtain ⟨j, hj, t, ht, hmod⟩ : ∃ j < 3, ∃ t < ds.getD (foldA l + j) 0, (3 * j + t) % foldM l = c / 2 := by
      unfold FoldOK at hr
      obtain ⟨h0, h1, h2⟩ := hr
      by_cases hq3 : c / 2 < 3
      · rcases h0 with h | h | h
        · exact ⟨0, by omega, c / 2, by simp only [Nat.add_zero]; omega, by simp [Nat.mod_eq_of_lt hq]⟩
        · exact ⟨2, by omega, foldM l - 6 + c / 2, by omega, by rw [show 3 * 2 + (foldM l - 6 + c / 2) = foldM l + c / 2 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hq]⟩
        · exact ⟨1, by omega, foldM l - 3 + c / 2, by omega, by rw [show 3 * 1 + (foldM l - 3 + c / 2) = foldM l + c / 2 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hq]⟩
      · by_cases hq6 : c / 2 < 6
        · rcases h1 with h | h | h
          · exact ⟨1, by omega, c / 2 - 3, by omega, by rw [show 3 * 1 + (c / 2 - 3) = c / 2 by omega, Nat.mod_eq_of_lt hq]⟩
          · exact ⟨0, by omega, c / 2, by simp only [Nat.add_zero]; omega, by simp [Nat.mod_eq_of_lt hq]⟩
          · exact ⟨2, by omega, foldM l - 6 + c / 2, by omega, by rw [show 3 * 2 + (foldM l - 6 + c / 2) = foldM l + c / 2 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hq]⟩
        · rcases h2 with h | h | h
          · exact ⟨2, by omega, c / 2 - 6, by omega, by rw [show 3 * 2 + (c / 2 - 6) = c / 2 by omega, Nat.mod_eq_of_lt hq]⟩
          · exact ⟨1, by omega, c / 2 - 3, by omega, by rw [show 3 * 1 + (c / 2 - 3) = c / 2 by omega, Nat.mod_eq_of_lt hq]⟩
          · exact ⟨0, by omega, c / 2, by simp only [Nat.add_zero]; omega, by simp [Nat.mod_eq_of_lt hq]⟩
    have hdj := hds (foldA l + j)
    have hp := (high j hj).2 (ds.getD (foldA l + j) 0 - 1 - t) (by omega)
    have hix : foldIx l (foldA l + j) (htW l - 1 - ds.getD (foldA l + j) 0 + (ds.getD (foldA l + j) 0 - 1 - t)) = c / 2 := by
      rw [foldIx, Nat.add_sub_cancel_left, show htW l - 2 - (htW l - 1 - ds.getD (foldA l + j) 0 + (ds.getD (foldA l + j) 0 - 1 - t)) = t by omega, hmod]
    rw [hix] at hp
    have hend : es.getD c 0 = (lowEnds v l (htTree l p.nat) (p.leafAt l)).getD c 0 := by
      rcases Nat.mod_two_eq_zero_or_one c with h0 | h0
      · have := congrArg Prod.fst hp
        rwa [pairOf, pairOf, show 2 * (c / 2) = c by omega] at this
      · have := congrArg Prod.snd hp
        rwa [pairOf, pairOf, show 2 * (c / 2) + 1 = c by omega] at this
    rw [e1, lowEnds, getD_map_range _ _ hca, getD_map_range _ _ hca] at hend
    have hwc := within_seqM w1 c hca
    rw [Nat.zero_add] at hwc
    exact chain_back hn hl p hca _ _ _ (Nat.sub_add_cancel (hds c)) hwc hend hs
  · have := (high (c - foldA l) (by omega)).1
    rwa [show foldA l + (c - foldA l) = c by omega] at this

/-- Layer `l` of `sg` is what the signer sent, and it signs `msg`. -/
structure LayerOk (v : Vals) (sw : SWords) (sc : SCtrs) (p : HTPos) (sg : ParsedSig) (authTop l : Nat) (msg : Node × Node) : Prop where
  pair : msg = v.msg p l
  ctr : (if h : l < 4 then sg.ctr ⟨l, h⟩ else 0) = sc l (htTree l p.nat) (p.leafAt l)
  word : ∃ ds, sw l (htTree l p.nat) (p.leafAt l) = some ds ∧
    ∀ c < htL l, sg.chainLike (1 + htChainOff l + c) = v.cv l (htTree l p.nat) (p.leafAt l) c (htW l - 1 - ds.getD c 0)
  rem : sg.carried l = (auth0Strip l (v.auth0 p l)).1
  nonce : sg.non l = v.nc l (htTree l p.nat) (shallow l (p.leafAt l)) (leafIdx l (p.leafAt l) / 2)
  /-- Every sibling above the nonce node, made from the honest node next to it, is the honest one. -/
  path : ∀ j ≤ lvls l (p.leafAt l), sibOf p sg (pkUnpackSum v.pk) authTop l j (v.nd l (htTree l p.nat) (shallow l (p.leafAt l) + 1 + j) (leafIdx l (p.leafAt l) / 2 ^ (j + 1))) =
    v.nd l (htTree l p.nat) (shallow l (p.leafAt l) + 1 + j) (leafIdx l (p.leafAt l) / 2 ^ (j + 1) ^^^ 1)

/-- What the end of layer `l` must be: the pair that the next layer signs, or the public key. -/
def EndGood (v : Vals) (p : HTPos) (l : Nat) (out : (Node × Node) × PublicKey) : Prop := if l = 3 then out.2 = v.pk else out.1 = v.msg p (l + 1)

theorem tree_three (p : HTPos) : htTree 3 p.nat = 0 := by
  have h0 : p.lf0.val < 512 := p.lf0.isLt
  have h1 : p.lf1.val < 1024 := lt_of_lt_of_le p.lf1.isLt (by decide)
  have h2 : p.lf2.val < 512 := p.lf2.isLt
  have h3 : p.lf3.val < 512 := lt_of_lt_of_le p.lf3.isLt (by decide)
  refine Nat.div_eq_of_lt ?_
  show p.lf0.val + p.lf1.val * 2 ^ 9 + p.lf2.val * 2 ^ 19 + p.lf3.val * 2 ^ 28 < 2 ^ 37
  omega

theorem top_back (hn : ¬ Strike h v sd sw sc Q) (p : HTPos) (sg : ParsedSig) (authTop : Nat) {l : Nat} (hl : l < 4) {nd : Node}
    {out : (Node × Node) × PublicKey} (hw : Within h Q (topM p sg (pkUnpackSum v.pk) authTop l nd)) (ho : evalWithAnswerFn h (topM p sg (pkUnpackSum v.pk) authTop l nd) = some out)
    (hg : EndGood v p l out) : nd = v.nd l (htTree l p.nat) (htHeight l - 1) (leafIdx l (p.leafAt l) / 2 ^ (lvls l (p.leafAt l) + 1)) ∧
      sibOf p sg (pkUnpackSum v.pk) authTop l (lvls l (p.leafAt l)) nd = v.nd l (htTree l p.nat) (htHeight l - 1) (leafIdx l (p.leafAt l) / 2 ^ (lvls l (p.leafAt l) + 1) ^^^ 1) := by
  obtain ⟨htop, -⟩ := leafIdx_top l hl _ (leafAt_lt p l hl)
  unfold topM at hw ho
  unfold EndGood at hg
  have hs : sibOf p sg (pkUnpackSum v.pk) authTop l (lvls l (p.leafAt l)) nd = if l = 3 then topJoin (pkUnpackSum v.pk) authTop nd else sibAt p sg (laySlot p l + lvls l (p.leafAt l)) nd := by
    simp [sibOf]
  rw [hs]
  generalize (if l = 3 then topJoin (pkUnpackSum v.pk) authTop nd else sibAt p sg (laySlot p l + lvls l (p.leafAt l)) nd) = sb at *
  generalize leafIdx l (p.leafAt l) / 2 ^ (lvls l (p.leafAt l) + 1) = idx at *
  dsimp only at hw ho
  have key : (order idx nd sb).1 = v.nd l (htTree l p.nat) (htHeight l - 1) 0 ∧ (order idx nd sb).2 = v.nd l (htTree l p.nat) (htHeight l - 1) 1 := by
    by_cases h3 : l = 3
    · subst h3
      rw [if_pos rfl] at hw ho hg
      rw [within_bind] at hw
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure] at ho
      have hit := (congrArg Prod.snd (Option.some.inj ho)).trans hg
      dsimp only at hit
      rw [tree_three]
      by_contra hb
      exact hn (.root (order idx nd sb) hw.1 hit hb)
    · rw [if_neg h3] at ho hg
      rw [evalWithAnswerFn_pure] at ho
      rw [← Option.some.inj ho] at hg
      exact Prod.mk.inj hg
  have e0 : idx / 2 = 0 := Nat.div_eq_of_lt htop
  exact order_back (f := fun i x => x = v.nd l (htTree l p.nat) (htHeight l - 1) i) (by rw [e0]; exact key.1) (by rw [e0]; exact key.2)

theorem non_lt {sg : ParsedSig} (he : Encodable sg) {t : Nat} (ht4 : t < 4) : sg.non t < 128 := by
  unfold ParsedSig.non; split_ifs with ht
  · exact (he.2.1 ⟨t, ht⟩).trans (mNonce_lt t ht4)
  · decide
/-- The few-time top's nonce sits in `idx1` (`wireRootN`). -/
theorem non_lt4 {sg : ParsedSig} (he : Encodable sg) : sg.non 4 < 512 := by
  unfold ParsedSig.non; split_ifs with ht
  · exact (he.2.1 ⟨4, ht⟩).trans mNonce_lt4
  · decide

/-- **One layer read backwards.** -/
theorem layer_back2 (hn : ¬ Strike h v sd sw sc Q) (hv : ∀ l tree lf ds, sw l tree lf = some ds → WotsOK l ds) (p : HTPos) {sg : ParsedSig}
    (he : Encodable sg) (authTop : Nat) {l : Nat} (hl : l < 4) (msg : Node × Node) {out : (Node × Node) × PublicKey}
    (hw : Within h Q (verifyLayerM p sg (pkUnpackSum v.pk) authTop l msg)) (ho : evalWithAnswerFn h (verifyLayerM p sg (pkUnpackSum v.pk) authTop l msg) = some out)
    (hg : EndGood v p l out) : LayerOk v sw sc p sg authTop l msg := by
  have hL : 0 < htL l ∧ 0 < N_HTX l ∧ 0 < htCarryT l := by interval_cases l <;> decide
  obtain ⟨htop, hH⟩ := leafIdx_top l hl _ (leafAt_lt p l hl)
  rw [verifyLayerM_eq, within_bind, within_hQuery, evalWithAnswerFn_hQuery] at hw
  rw [verifyLayerM_eq, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at ho
  obtain ⟨hq, hw⟩ := hw
  rcases hdec : decodeHWots l (h (wireHWots l (htTree l p.nat) (p.leafAt l) (if h : l < 4 then sg.ctr ⟨l, h⟩ else 0) msg.1 msg.2)) with _ | ⟨ds, c⟩
  · rw [hdec] at ho; cases ho
  rw [hdec] at ho hw
  dsimp only at ho hw
  by_cases hr : FoldOK l ds
  swap
  · rw [if_pos hr] at ho; cases ho
  rw [if_neg (not_not.2 hr)] at ho hw
  rcases hj : auth0Join l (sg.carried l) c with _ | a0
  · rw [hj] at ho; cases ho
  rw [hj] at ho hw
  dsimp only at ho hw
  obtain ⟨hds, hc⟩ := decode_spec hl hdec
  rw [restM, within_bind, within_bind, within_bind, within_hQuery] at hw
  rw [restM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_bind] at ho
  simp only [evalWithAnswerFn_hQuery] at hw ho
  obtain ⟨w1, w3, w4, w5⟩ := hw
  -- the path
  obtain ⟨t1, t2⟩ := top_back hn p sg authTop hl w5 ho hg
  have hp2 : ∀ j, leafIdx l (p.leafAt l) / 2 / 2 ^ j = leafIdx l (p.leafAt l) / 2 ^ (j + 1) := fun j => by rw [Nat.div_div_eq_div_mul, ← pow_succ']
  obtain ⟨c1, c2⟩ := climb_back2 (f := v.nd l (htTree l p.nat)) _ _ _ _ _ (fun j hj a b hq hit => by
    by_contra hb
    exact hn (.node l p j _ _ a b hl hj rfl (hp2 (j + 1)) hq hit hb)) w4 (by rw [hH, hp2]; exact t1)
  rw [t1] at t2
  -- the node with the nonce
  obtain ⟨hnon, n1, n2⟩ : _ ∧ _ ∧ _ := by
    by_contra hb
    exact hn (.low l p _ _ _ hl (non_lt he hl) w3 c1 hb)
  obtain ⟨hleaf, e0⟩ := order_back (f := fun i x => x = v.nd l (htTree l p.nat) (shallow l (p.leafAt l)) i) n1 n2
  -- the chains
  have hch := fun c (hc : c < htL l) => leaf_back hn hl p (wotsOK_getD hds) hr w1 hleaf hc
  have hsw := word_back hv hL.1 hds fun c hc => (hch c hc).2
  -- the sibling leaf and the counter
  have hst := auth0Strip_join hc hj
  have e0 : a0 = v.auth0 p l := e0
  rw [e0] at hst
  have hcall : (if h : l < 4 then sg.ctr ⟨l, h⟩ else 0) = sc l (htTree l p.nat) (p.leafAt l) ∧ msg = v.msg p l := by
    by_contra hne
    refine hn (.ctr l p _ msg hl (by rw [dif_pos hl]; exact he.1 ⟨l, hl⟩) hq hne ⟨ds, hsw, ?_⟩)
    unfold decodeHWotsTarget
    rw [hdec, hst]
    exact if_pos rfl
  refine ⟨hcall.2, hcall.1, ⟨ds, hsw, fun c hc => (hch c hc).1⟩, by rw [hst], hnon, fun j hj' => ?_⟩
  rcases Nat.lt_or_ge j (lvls l (p.leafAt l)) with hlt | hge
  · have := c2 j hlt
    rw [hp2, show shallow l (p.leafAt l) + 1 + j - shallow l (p.leafAt l) - 1 = j by omega] at this
    rw [sibOf, if_neg (by omega)]; exact this
  · obtain rfl : j = lvls l (p.leafAt l) := by omega
    rw [hH]; exact t2

end

end ShrincsGolfCandidate.S2769.Bind2
