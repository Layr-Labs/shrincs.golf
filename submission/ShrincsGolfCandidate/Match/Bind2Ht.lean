-- Modified 2026-12-18 by Kasimir to use paired digest selections and owner-dependent digits.
import ShrincsGolfCandidate.Match.PairedView
-- Modified 2026-12-18 by Kasimir for the paired first-layer row and cover test.
import ShrincsGolfCandidate.Match.PairedProg
import ShrincsGolfCandidate.Match.RedPlantUp
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.S54F.Bind
import ShrincsGolfCandidate.Match.RedPlantSite2
import ShrincsGolfCandidate.Match.Bind
set_option debug.skipKernelTC true

/-!
# Honest values, strikes with ranges, and one layer (`Bind2Ht.lean`)

`Vals` holds every honest value of a key. `Strike` lists the bad calls; each one names its site on the route of a real position `p`, and nonces and
counters are in range. **The ranges are needed**: nonce `n + 128` is the same hash call as nonce `n` (7-bit field). `layer_back2`: a layer that ends in
the honest top pair (layer 3: in the public key) has a strike, or is what the signer sent.

The last nine chains absorb pairs across three tiers. The verifier
uses the actual per-chain widths. A single physical step has one target,
including when a scheduled pair is padded.
-/

namespace ShrincsGolfCandidate.S2769.Bind2

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2769.Bind (SWords SCtrs lvls sibOf topM leafIdx_top leafAt_lt
  auth0Strip_join)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order eval_seqM evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Red (Within within_bind within_hQuery within_seqM order_back eval_seqM_range getD_map_range EdgeK GuardK)

def pairedRow (l : Fin 4) : S54F.Row :=
  ⟨l, PairedVerify.NewRow.cuts l, PairedVerify.verifySteps l⟩

theorem row_fin (l : Fin 4) : PairedVerify.row l = pairedRow l := by
  fin_cases l <;> rfl

theorem row_top (l : Fin 4) (c : Nat) :
    (pairedRow l).top c = PairedVerify.NewRow.width l c - 1 := rfl

theorem word_iff_valid (l : Fin 4) (ds : List Nat) :
    PairedVerify.WotsOK l ds ↔ ds.length = (pairedRow l).size ∧
        (pairedRow l).Valid (fun c => ds.getD c 0) := by
  rw [PairedVerify.WotsOK, row_fin]

def Kn (sw : SWords) (l tree lf c st : Nat) : Prop :=
  ∃ ds, sw l tree lf = some ds ∧ PairedVerify.NewRow.width l c - 1 - ds.getD c 0 ≤ st

theorem decodeU_eq (l t : Nat) (a : BitVec 256) :
    Red.decodeU l t a = match PairedVerify.decodeHWots l a with
      | some (ds,c) => if c = t then some ds else none
      | none => none := by
  by_cases z : l = 0
  · subst l
    rw [Red.decodeU, if_pos rfl, HT0.offer_words, HT0.checked, PairedVerify.decodeHWots_zero]
    cases HT0.check a with
    | none => rfl
    | some v =>
      rcases v with ⟨ds,c⟩
      by_cases e : c = t <;> simp only [e, if_true, if_false, Option.map_some, Option.map_none]
  simp only [Red.decodeU, if_neg z, PairedVerify.decodeHWots_tail z, decodeHWotsTarget]
  rcases S2769.decodeHWots l a with _ | ⟨ds,c⟩ <;> rfl

/-! ### Values and strikes -/

/-- Honest values of a key. Nothing here says how the signer found them. -/
structure Vals where
  /-- Hypertree: value after `st` steps of chain `c` of leaf `(l, tree, lf)`; node `i` at height `k`; nonce of the leaf at `(k, i)`. -/
  cv : Nat → Nat → Nat → Nat → Nat → Node
  nd : Nat → Nat → Nat → Nat → Node
  nc : Nat → Nat → Nat → Nat → Nat
  /-- Few-time layer at address `pos`. Value after `st` steps of the chain on node `i` of level `d`, round `r`, owner `o`. Step 0 is the node. -/
  ed : Nat → Nat → Nat → Nat → Nat → Nat → Node
  /-- Guard chain of leaf `x` of owner `o`, before its last step. -/
  gd : Nat → Nat → Nat → Nat → Node
  /-- Node `i` at height `k` of the tree over the round-0 owners, and the nonce of eighth `i` in owner `o`. -/
  tr : Nat → Nat → Nat → Node
  rn : Nat → Nat → Nat → Nat
  pk : PublicKey

/-- Guard chain; its end is the leaf node. -/
def Vals.gv (v : Vals) (pos o x st : Nat) : Node := if st = 17 then v.ed pos 14 o 1 x 0 else v.gd pos o x st
/-- The pair that layer `l` signs on the route of `p`. -/
def Vals.msg (v : Vals) (p : HTPos) : Nat → Node × Node
  | 0 => (v.tr p.nat (p.uLog - 1) 0, v.tr p.nat (p.uLog - 1) 1)
  | l + 1 => (v.nd l (htTree l p.nat) (htHeight l - 1) 0, v.nd l (htTree l p.nat) (htHeight l - 1) 1)
/-- The sibling of the signing leaf. -/
def Vals.auth0 (v : Vals) (p : HTPos) (l : Nat) : Node := v.nd l (htTree l p.nat) (shallow l (p.leafAt l)) (leafIdx l (p.leafAt l) ^^^ 1)

/-- Choices signed at position `p` (`histAt` of `CovGame.lean`). -/
def signedAt (sd : List PairedVerify.Item) (p : HTPos) : Set CodeW.Paired.Selection := {c | ⟨p, c⟩ ∈ sd}

/-- `x` is the honest chain value, and the signatures in `sd` make it known. -/
def EOk (v : Vals) (sd : List PairedVerify.Item) (p : HTPos) (r o d i st : Nat) (x : Node) : Prop :=
  x = v.ed p.nat r o d i st ∧ CodeW.View.EdgeK p.U (signedAt sd p) r o d i st
/-- The two chain ends on top of owner `o`. -/
def TopOk (v : Vals) (sd : List PairedVerify.Item) (p : HTPos) (r o : Nat) (t : Node × Node) : Prop :=
  EOk v sd p r o 0 0 (CodeW.capAt p.U o r 0) t.1 ∧ EOk v sd p r o 0 1 (CodeW.capAt p.U o r 0) t.2

abbrev htAddr (l : Fin 4) (p : HTPos) := address (htTree l p.nat) (p.leafAt l)
abbrev htTable (v : Vals) (l : Fin 4) (p : HTPos) : S54F.Table :=
  v.cv l (htTree l p.nat) (p.leafAt l)
abbrev htEnd (v : Vals) (l : Fin 4) (p : HTPos) :=
  v.nd l (htTree l p.nat) (shallow l (p.leafAt l)) (leafIdx l (p.leafAt l))
abbrev htNonce (v : Vals) (l : Fin 4) (p : HTPos) :=
  v.nc l (htTree l p.nat) (shallow l (p.leafAt l)) (leafIdx l (p.leafAt l))
abbrev htWord (sw : SWords) (l : Fin 4) (p : HTPos) :=
  sw l (htTree l p.nat) (p.leafAt l)

theorem posU_at (p : HTPos) : Red.posU p.nat = p.U := by
  have ht : ∀ l < 4, Red.htLeaf l p.nat = p.leafAt l := by
    have := Red.HTPos.lt p
    intro l hl
    interval_cases l <;> simp only [Red.htLeaf, htBitOffset, htHeight, HTPos.nat, HTPos.leafAt] <;> omega
  unfold Red.posU HTPos.U Red.posULog
  rw [ht 1 (by decide), ht 3 (by decide)]
  rfl

/-- The circuit coordinate of a verifier merge on the route of a position. -/
def mergeSite (p : HTPos) {r o x : Nat} (hr : r < 14) (ho : o < nOwners p.U r)
    (hx : x < 2 ^ roundL r) : Red.Site :=
  .bgsMerge (Red.posFin p) ⟨r, hr⟩ ⟨o, by
    change o < nOwners (Red.posU p.nat) r
    rw [posU_at]
    exact ho⟩ ⟨x, hx⟩

/-- **A strike**: a call of `Q` gives an honest value, but its input is not the honest one, or not known from the signatures. -/
inductive Strike (h : Hash) (v : Vals) (sd : List PairedVerify.Item) (sw : SWords) (sc : SCtrs) (Q : Query → Prop) : Prop
  | chain (l : Fin 4) (p : HTPos) (c st : Nat) (w : S54F.Table) (x : Node)
      (hc : c < (pairedRow l).size) (hs : st < (pairedRow l).top c)
      (hq : Q ((pairedRow l).query (htAddr l p) w c st x))
      (hit : chainNodeOf (h ((pairedRow l).query (htAddr l p) w c st x)) =
        htTable v l p c (st+1))
      (bad : ¬ ((pairedRow l).query (htAddr l p) w c st x =
        (pairedRow l).query (htAddr l p) (htTable v l p) c st (htTable v l p c st) ∧
        Kn sw l (htTree l p.nat) (p.leafAt l) c st))
  | leaf (l : Fin 4) (p : HTPos) (n : Nat) (w : S54F.Table) (hn : n < mNonce l)
      (hq : Q ((pairedRow l).finish (htAddr l p) n w))
      (hit : leafNodeOf l (h ((pairedRow l).finish (htAddr l p) n w)) = htEnd v l p)
      (bad : ¬ (n = htNonce v l p ∧ (pairedRow l).roots w =
        (pairedRow l).roots (htTable v l p) ∧ (htWord sw l p).isSome))
  /-- The node above two leaves always uses step zero. -/
  | low (l : Nat) (p : HTPos) (a b : Node) (hl : l < 4)
      (hq : Q (wireHN l (htTree l p.nat) (leafIdx l (p.leafAt l) / 2) (shallow l (p.leafAt l)) 0 a b))
      (hit : merkleNodeOf (h (wireHN l (htTree l p.nat) (leafIdx l (p.leafAt l) / 2) (shallow l (p.leafAt l)) 0 a b)) =
        v.nd l (htTree l p.nat) (shallow l (p.leafAt l) + 1) (leafIdx l (p.leafAt l) / 2))
      (bad : ¬ (a = v.nd l (htTree l p.nat) (shallow l (p.leafAt l)) (2 * (leafIdx l (p.leafAt l) / 2)) ∧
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
        Red.decodeU l (auth0Strip l (v.auth0 p l)).2 (h (wireHWots l (htTree l p.nat) (p.leafAt l) c m.1 m.2)) = some ds)
  | guard (p : HTPos) (o i st : Nat) (x : Node) (ho : o < 512) (hi : i < 4) (hst : st < 17) (hq : Q (wireBgsGuard p.nat 14 o 2 i st x))
      (hit : ftsRed 14 2 st (h (wireBgsGuard p.nat 14 o 2 i st x)) = v.gv p.nat o i (st + 1))
      (bad : ¬ (x = v.gv p.nat o i st ∧ CodeW.View.GuardK p.U (signedAt sd p) o i st))
  | edge (p : HTPos) (r o d i st : Nat) (x : Node) (hr : r < 15) (ho : o < nOwners p.U r) (hd : d < roundL r) (hi : i < 2 ^ (d + 1)) (hst : st < CodeW.capAt p.U o r d)
      (hq : Q (wireBgsGuard p.nat r o d i st x)) (hit : chainNodeOf (h (wireBgsGuard p.nat r o d i st x)) = v.ed p.nat r o d i (st + 1))
      (bad : ¬ EOk v sd p r o d i st x)
  /-- A virtual leaf requires both physical calls on this same candidate pair. -/
  | merge (p : HTPos) (r o x : Nat) (t : Node × Node) (hr : r < 14) (ho : o < nOwners p.U r) (hx : x < 2 ^ roundL r)
      (hq : ∀ q ∈ Red.mergeQueries (mergeSite p hr ho hx) t, Q q)
      (hit : Red.mergeEval h (mergeSite p hr ho hx) t = v.ed p.nat r o (roundL r - 1) x 0)
      (bad : ¬ TopOk v sd p (r + 1) (child r o x) t)
  /-- Node `i` of level `d` inside an owner, from two chain ends of level `d + 1`. -/
  | inner (p : HTPos) (r o d i n : Nat) (a b : Node) (hr : r < 15) (ho : o < nOwners p.U r)
      (hd : d + 1 < roundL r) (hi : i < 2 ^ (d + 1)) (hn : n < mNonce 4)
      (hq : Within h Q (ftsNodeM p.nat r o (d+1) i n a b))
      (hit : evalWithAnswerFn h (ftsNodeM p.nat r o (d+1) i n a b) = v.ed p.nat r o d i 0)
      (bad : ¬ (EOk v sd p r o (d+1) (2*i) (CodeW.capAt p.U o r (d+1)) a ∧
        EOk v sd p r o (d+1) (2*i+1) (CodeW.capAt p.U o r (d+1)) b ∧
        (r = 0 → d+1 = 3 → n = v.rn p.nat o i)))
  /-- Output binding at the owner root is unconditional. -/
  | owner (p : HTPos) (o : Nat) (t : Node × Node) (ho : o < p.U)
      (hq : Q (wireRootN p.nat o 0 t.1 t.2))
      (hit : merkleNodeOf (h (wireRootN p.nat o 0 t.1 t.2)) = v.tr p.nat 0 o)
      (bad : ¬ TopOk v sd p 0 o t)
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
variable {h : Hash} {v : Vals} {sd : List PairedVerify.Item} {sw : SWords} {sc : SCtrs} {Q : Query → Prop}

open S54F (Row)
open S2795.Red (asked)

/-- Translate a local row strike to the verifier's ranged strike event.
A known step must be at or beyond this word's chain-specific opening. -/
theorem row_strike {l : Fin 4} {p : HTPos} {ds : List Nat} (hs : htWord sw l p = some ds)
    {R : Query → Prop} (hq : ∀ q, R q → Q q)
    (bad : (pairedRow l).Strike (htAddr l p) h R (htTable v l p) (htNonce v l p)
      (fun c => ds.getD c 0) (htEnd v l p)) : Strike h v sd sw sc Q := by
  cases bad with
  | step c st w x hc ht hq' hit bad =>
    refine .chain l p c st w x hc ht (hq _ hq') hit ?_
    rintro ⟨eq,d,hd,le⟩
    obtain rfl : ds = d := Option.some.inj (hs.symm.trans hd)
    exact bad ⟨eq,by rw [Row.start,row_top]; exact le⟩
  | leaf n w hn hq' hit bad =>
    refine .leaf l p n w hn (hq _ hq') hit ?_
    rintro ⟨eq,er,_⟩
    apply bad
    rw [Row.finish,Row.finish,eq,er]

/-- For a generated leaf, every different accepted opening gives a strike
on a query actually made by this verifier. -/
theorem binding {l : Fin 4} {p : HTPos} {ds : List Nat} {n : Nat}
    {d : S54F.Digits} {send seed : S54F.Sends}
    (hs : htWord sw l p = some ds)
    (had : (pairedRow l).Admissible (fun i => ds.getD i 0))
    (hn : htNonce v l p < mNonce l)
    (ht : htTable v l p =
      (evalWithAnswerFn h ((pairedRow l).generateM (htAddr l p) (htNonce v l p) seed)).2)
    (hz : htEnd v l p = evalWithAnswerFn h ((pairedRow l).keygenM (htAddr l p) (htNonce v l p) seed))
    (hw : Within h Q ((pairedRow l).verifyM (htAddr l p) n d send))
    (hit : evalWithAnswerFn h ((pairedRow l).verifyM (htAddr l p) n d send) = some (htEnd v l p))
    (fresh : ¬ (n = htNonce v l p ∧ ∀ c < (pairedRow l).size, d c = ds.getD c 0 ∧
      send c = (pairedRow l).reveal (htTable v l p) (fun i => ds.getD i 0) c)) :
    Strike h v sd sw sc Q := by
  apply row_strike hs hw
  rw [ht, hz]
  rw [hz] at hit
  rw [ht] at fresh
  exact Row.binding had hn hit fresh

/-- The signer may never have opened this leaf. First force an opening
via the actual finish query, then use the planted-table form of binding. -/
theorem leaf_back (hn : ¬ Strike h v sd sw sc Q)
    (hv : ∀ l tree lf ds, sw l tree lf = some ds → PairedVerify.WotsOK l ds)
    (l : Fin 4) (p : HTPos) {ds : List Nat} (hds : PairedVerify.WotsOK l ds) (hr : PairedVerify.FoldOK l ds)
    {n : Nat} (hN : n < mNonce l) {x : Nat → Node}
    (hw : Within h Q (PairedVerify.foldLeafM l (htTree l p.nat) (p.leafAt l) n ds x))
    (hit : evalWithAnswerFn h (PairedVerify.foldLeafM l (htTree l p.nat) (p.leafAt l) n ds x) = htEnd v l p) :
    n = htNonce v l p ∧ htWord sw l p = some ds ∧
      ∀ c < htL l, x c = htTable v l p c (PairedVerify.NewRow.width l c - 1 - ds.getD c 0) := by
  rw [PairedVerify.foldLeafM,row_fin] at hw hit
  rw [PairedVerify.FoldOK,row_fin] at hr
  obtain ⟨hlen,hvalid⟩ := (word_iff_valid l ds).mp hds
  let r := pairedRow l
  let a := htAddr l p
  let d := fun c => ds.getD c 0
  let w := evalWithAnswerFn h (r.runM a d x r.size)
  have last : n = htNonce v l p ∧ r.roots w = r.roots (htTable v l p) ∧
      (htWord sw l p).isSome := by
    by_contra hb
    refine hn (.leaf l p n w hN ?_ ?_ hb)
    · rw [Row.foldM, within_bind, Row.leafM, within_bind, within_hQuery] at hw
      exact hw.2.1
    · simp only [Row.foldM, Row.leafM, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
        evalWithAnswerFn_hQuery] at hit
      exact hit
  obtain ⟨zs,hs⟩ := Option.isSome_iff_exists.mp last.2.2
  obtain ⟨hlen',hz⟩ := (word_iff_valid l zs).mp (hv _ _ _ _ hs)
  have hgood : n < mNonce r.layer ∧ r.Admissible d := ⟨hN,hvalid,hr⟩
  have safe : ¬ r.Strike a h Q (htTable v l p) (htNonce v l p)
      (fun c => zs.getD c 0) (htEnd v l p) := fun hb => hn (row_strike hs (fun _ q => q) hb)
  have hvf : Within h Q (r.verifyM a n d x) := by
    rw [Row.verifyM,if_pos hgood,within_bind]
    exact ⟨hw,fun _ hm => by cases hm⟩
  have hh : evalWithAnswerFn h (r.verifyM a n d x) = some (htEnd v l p) := by
    rw [Row.verifyM,if_pos hgood,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    exact congrArg some hit
  obtain ⟨hno,allc⟩ := Row.leaf_back safe hz (last.1 ▸ hN : htNonce v l p < mNonce l) hvf hh
  have he : ds = zs := Bind.list_eq hlen hlen' (fun c hc => (allc c hc).1)
  subst zs
  refine ⟨hno,hs,fun c hc => ?_⟩
  have hcr : c < r.size := by rw [Row.shape r |>.2.1]; exact hc
  have e := (allc c hcr).2
  rw [Row.reveal,Row.start,row_top] at e
  exact e

/-- Layer `l` of `sg` is what the signer sent, and it signs `msg`. -/
structure LayerOk (v : Vals) (sw : SWords) (sc : SCtrs) (p : HTPos) (sg : ParsedSig) (authTop l : Nat) (msg : Node × Node) : Prop where
  pair : msg = v.msg p l
  ctr : (if h : l < 4 then sg.ctr ⟨l, h⟩ else 0) = sc l (htTree l p.nat) (p.leafAt l)
  word : ∃ ds, sw l (htTree l p.nat) (p.leafAt l) = some ds ∧
    ∀ c < htL l, sg.chainLike (1 + htChainOff l + c) = v.cv l (htTree l p.nat) (p.leafAt l) c (PairedVerify.NewRow.width l c - 1 - ds.getD c 0)
  rem : sg.carried l = (auth0Strip l (v.auth0 p l)).1
  nonce : sg.non l = v.nc l (htTree l p.nat) (shallow l (p.leafAt l)) (leafIdx l (p.leafAt l))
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

theorem non_lt {sg : ParsedSig} (he : Encodable sg) {t : Nat} (ht : t < 5) : sg.non t < mNonce t := by
  rw [ParsedSig.non, dif_pos ht]
  exact he.2.1 ⟨t, ht⟩

/-- **One layer read backwards.** -/
theorem layer_back2 (hn : ¬ Strike h v sd sw sc Q) (hv : ∀ l tree lf ds, sw l tree lf = some ds → PairedVerify.WotsOK l ds) (p : HTPos) {sg : ParsedSig}
    (he : Encodable sg) (authTop : Nat) {l : Nat} (hl : l < 4) (msg : Node × Node) {out : (Node × Node) × PublicKey}
    (hw : Within h Q (PairedVerify.verifyLayerM p sg (pkUnpackSum v.pk) authTop l msg)) (ho : evalWithAnswerFn h (PairedVerify.verifyLayerM p sg (pkUnpackSum v.pk) authTop l msg) = some out)
    (hg : EndGood v p l out) : LayerOk v sw sc p sg authTop l msg := by
  have hL : 0 < htL l ∧ 0 < N_HTX l ∧ 0 < htCarryT l := by interval_cases l <;> decide
  obtain ⟨htop, hH⟩ := leafIdx_top l hl _ (leafAt_lt p l hl)
  rw [PairedVerify.NewRow.verifyLayerM_eq, within_bind, within_hQuery, evalWithAnswerFn_hQuery] at hw
  rw [PairedVerify.NewRow.verifyLayerM_eq, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at ho
  obtain ⟨hq, hw⟩ := hw
  rcases hdec : PairedVerify.decodeHWots l (h (wireHWots l (htTree l p.nat) (p.leafAt l) (if h : l < 4 then sg.ctr ⟨l, h⟩ else 0) msg.1 msg.2)) with _ | ⟨ds, c⟩
  · rw [hdec] at ho; cases ho
  rw [hdec] at ho hw
  dsimp only at ho hw
  by_cases hr : PairedVerify.FoldOK l ds
  swap
  · rw [if_pos hr] at ho; cases ho
  rw [if_neg (not_not.2 hr)] at ho hw
  rcases hj : auth0Join l (sg.carried l) c with _ | a0
  · rw [hj] at ho; cases ho
  rw [hj] at ho hw
  dsimp only at ho hw
  obtain ⟨hds, hc⟩ := PairedVerify.decode_spec hl hdec
  rw [PairedVerify.NewRow.restM, within_bind, within_bind, within_bind, within_hQuery] at hw
  rw [PairedVerify.NewRow.restM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_bind] at ho
  simp only [evalWithAnswerFn_hQuery] at hw ho
  obtain ⟨w1, w3, w4, w5⟩ := hw
  -- the path
  obtain ⟨t1, t2⟩ := top_back hn p sg authTop hl w5 ho hg
  have hp2 : ∀ j, leafIdx l (p.leafAt l) / 2 / 2 ^ j = leafIdx l (p.leafAt l) / 2 ^ (j + 1) := fun j => by rw [Nat.div_div_eq_div_mul, ← pow_succ']
  obtain ⟨c1, c2⟩ := climb_back2 (f := v.nd l (htTree l p.nat)) _ _ _ _ _ (fun j hj a b hq hit => by
    by_contra hb
    exact hn (.node l p j _ _ a b hl hj rfl (hp2 (j + 1)) hq hit hb)) w4 (by rw [hH, hp2]; exact t1)
  rw [t1] at t2
  -- The leaf pair is joined at step zero.
  obtain ⟨n1, n2⟩ : _ ∧ _ := by
    by_contra hb
    exact hn (.low l p _ _ hl w3 c1 hb)
  obtain ⟨hleaf, e0⟩ := order_back (f := fun i x => x = v.nd l (htTree l p.nat) (shallow l (p.leafAt l)) i) n1 n2
  -- the chains
  obtain ⟨hnon, hsw, hch⟩ := leaf_back hn hv ⟨l,hl⟩ p hds hr (non_lt he (by omega)) w1 hleaf
  -- the sibling leaf and the counter
  have hst := auth0Strip_join hc hj
  have e0 : a0 = v.auth0 p l := e0
  rw [e0] at hst
  have hcall : (if h : l < 4 then sg.ctr ⟨l, h⟩ else 0) = sc l (htTree l p.nat) (p.leafAt l) ∧ msg = v.msg p l := by
    by_contra hne
    refine hn (.ctr l p _ msg hl (by rw [dif_pos hl]; exact he.1 ⟨l, hl⟩) hq hne ⟨ds, hsw, ?_⟩)
    rw [decodeU_eq]
    rw [hdec, hst]
    exact if_pos rfl
  refine ⟨hcall.2, hcall.1, ⟨ds, hsw, hch⟩, by rw [hst], hnon, fun j hj' => ?_⟩
  rcases Nat.lt_or_ge j (lvls l (p.leafAt l)) with hlt | hge
  · have := c2 j hlt
    rw [hp2, show shallow l (p.leafAt l) + 1 + j - shallow l (p.leafAt l) - 1 = j by omega] at this
    rw [sibOf, if_neg (by omega)]; exact this
  · obtain rfl : j = lvls l (p.leafAt l) := by omega
    rw [hH]; exact t2

end

end ShrincsGolfCandidate.S2769.Bind2
namespace ShrincsGolfCandidate.S2769.Bind2
open ShrincsGolf S2795.Wire S54F Scheme.Fold
open Red (wotsLeafAt)
open Red.PkACD (siteAddr arity)

theorem htAddr_spec (l : Fin 4) (p : HTPos) :
    (htAddr l p).tree.val = htTree l p.nat ∧ (htAddr l p).leaf.val = p.leafAt l :=
  ⟨Nat.mod_eq_of_lt (Red.PkACD.tree_lt l (wotsLeafAt l p).tree),
   Nat.mod_eq_of_lt ((Red.leafAt_lt p l.isLt).trans_le ((Red.PkACD.htN_le l).trans (by decide)))⟩

/-- The extra zero contributes neither a high bit nor a payload word. -/
theorem wire_pad (l t i c st : Nat) (x y : Node) :
    wireFold l t i c st x (y,0) =
      wireCircuit 1 (by decide) S2795.KIND_F_HT l t i c st [x,y] := by
  unfold wireFold wireCircuit
  apply congrArg (mkQuery 1 (by decide))
  funext j
  dsimp only
  split
  · rfl
  split
  · rfl
  unfold nodesPayloadWord
  generalize (j-2)/2 = n
  rcases n with _|_|_|n <;> try rfl
  change (if (j-2)%2 = 0 then S2795.nodeLo0 0 else S2795.nodeLo1 0) = 0
  split <;> rfl

variable {l : Fin 4} {c st : Nat}

def chainSite (p : HTPos) (hc : c < (pairedRow l).size) (hs : st < (pairedRow l).top c) :
    Red.Site := .htF l (wotsLeafAt l p).tree (wotsLeafAt l p).leaf
      ⟨c,by rw [(pairedRow l).shape.2.1] at hc; exact hc⟩ ⟨st,by rw [row_top] at hs; exact hs⟩

theorem chain_addr (p : HTPos) (hc : c < (pairedRow l).size) (hs : st < (pairedRow l).top c) :
    (pairedRow l).site (htAddr l p) c st = siteAddr (chainSite p hc hs) := by
  rw [Row.site,(htAddr_spec l p).1,(htAddr_spec l p).2]
  rfl

def chainInputs (r : Row) (w : Table) (c st : Nat) (x : Node) : List Node :=
  let i := r.ix c st
  if c < r.plain then [x]
  else if r.pad i then [x,(r.pair w i).1] else [x,(r.pair w i).1,(r.pair w i).2]

theorem chain_query (p : HTPos) (hc : c < (pairedRow l).size) (hs : st < (pairedRow l).top c)
    (w : Table) (x : Node) :
    let xs := chainInputs (pairedRow l) w c st x
    xs.length = arity (chainSite p hc hs) ∧
    (pairedRow l).query (htAddr l p) w c st x = Red.siteQuery (chainSite p hc hs) xs := by
  dsimp only [chainInputs,chainSite,arity,Red.siteQuery,wotsLeafAt]
  rw [row_fin,Row.query,(htAddr_spec l p).1,(htAddr_spec l p).2]
  split
  · exact ⟨rfl,rfl⟩
  split
  · rename_i hp
    refine ⟨rfl,?_⟩
    simp only [Row.pair,if_pos hp]
    exact wire_pad _ _ _ _ _ _ _
  · exact ⟨rfl,rfl⟩

theorem leaf_query (l : Fin 4) (p : HTPos) (n : Fin (mNonce l)) (w : Table) :
    (pairedRow l).finish (htAddr l p) n w =
      Red.siteQuery (.htLeaf l (wotsLeafAt l p).tree (wotsLeafAt l p).leaf n) ((pairedRow l).roots w) := by
  rw [Row.finish,(htAddr_spec l p).1,(htAddr_spec l p).2]
  rfl
end ShrincsGolfCandidate.S2769.Bind2
