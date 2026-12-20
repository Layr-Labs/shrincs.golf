-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.RedCircuitSign
import ShrincsGolfCandidate.S2795.RedOverWots
import Mathlib.Data.List.GetD

/-!
# The honest signer outputs circuit values (`RedSign.lean`)

`leafWord h v w` is the counter and word that leaf `w` finds for the pair of
the circuit. It depends on the leaf only, so a leaf opens one word, whatever the order of the messages.

`eval_signLayerM`, `eval_signAttemptM`, `eval_signLoopM`, `signIdeal_circuit`: for every hash, key and message, a signature is the encoding
of `sigVals`, which holds circuit values only, for the first digest whose four leaves all find a word.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-! ### Counter search -/

theorem decodeHWots_ok {l : Nat} (hl : l < 4) {a : BitVec 256} {x : List Nat × Nat} (h : decodeHWots l a = some x) : WotsOK l x.1 := by
  simp only [decodeHWots] at h
  split_ifs at h
  obtain rfl := Option.some.inj h
  exact unrankWots_ok hl (Nat.mod_lt _ (by interval_cases l <;> decide))

theorem decodeHWotsTarget_iff {l t : Nat} {a : BitVec 256} {ds : List Nat} : decodeHWotsTarget l t a = some ds ↔ decodeHWots l a = some (ds, t) := by
  unfold decodeHWotsTarget
  rcases decodeHWots l a with _ | ⟨v, c⟩
  · simp
  · by_cases hc : c = t <;> simp [hc]

theorem decodeHWotsTarget_ok {l t : Nat} (hl : l < 4) {a : BitVec 256} {ds : List Nat} (h : decodeHWotsTarget l t a = some ds) : WotsOK l ds :=
  decodeHWots_ok hl (decodeHWotsTarget_iff.1 h)

/-! ### One layer -/

/-- Rows of the tree of leaf `w` below the root, and of the top tree. -/
def rowsOf (v : CircuitVals) (w : WotsLeaf) : List (List Node) := (List.range (htHeight w.l.val)).map (htRow v w.l w.tree)
def topRows (v : CircuitVals) : List (List Node) := (List.range 9).map (htRow v 3 ⟨0, by decide⟩)

/-- **Counter and word of leaf `w`.** -/
def leafWord (h : Hash) (v : CircuitVals) (w : WotsLeaf) : Option (Nat × List Nat) :=
  searchV (decodeHWotsTarget w.l.val (auth0CarryOf v w)) (skipOK w.l.val) (fun c => h (wotsQuery w c (msgPair v w).1 (msgPair v w).2))
    (htMaxCtr w.l.val) 0 SKIP_K

/-- What the layer of leaf `w` adds to a signature, for counter and word `x`: circuit values only. -/
def layerOut (v : CircuitVals) (w : WotsLeaf) (x : Nat × List Nat) : LayerOut :=
  ⟨x.1, (auth0Strip w.l.val (labelNode v (.inr (auth0Site w)))).1, openedAt v w.l w.tree w.leaf x.2, authPath (rowsOf v w) w.l.val w.leaf.val,
    if w.l.val = 3 then (0, 0) else topPair (rowsOf v w) w.l.val⟩

theorem wotsLeafAt_three (p : HTPos) : wotsLeafAt 3 p = ⟨3, ⟨0, by decide⟩, p.lf3⟩ := by
  have e : (⟨htTree 3 p.nat, htTree_lt (by decide) p.nat_lt⟩ : TreeN 3) = ⟨0, by decide⟩ := by
    have := htTree_lt (l := 3) (by decide) p.nat_lt
    apply Fin.ext; change htTree 3 p.nat < 1 at this; dsimp only; omega
  unfold wotsLeafAt
  exact congrArg (fun t : TreeN 3 => (⟨3, t, p.lf3⟩ : WotsLeaf)) e

/-- All chain starts and guard starts are the ones that the scheme derives from `sk`. -/
structure Starts (h : Hash) (sk : BitVec 128) (v : CircuitVals) : Prop where
  tree : ∀ l tree, TreeStarts h sk v l tree
  guard : ∀ pos, GuardStarts h sk v pos

section
variable {h : Hash} {v : CircuitVals} (ha : SiteAgrees h v)
include ha

/-! ### One attempt -/

omit ha in
/-- Counters and words of the four leaves on the route of `p`, if all four find one. -/
def routeWords (h : Hash) (v : CircuitVals) (p : HTPos) : Option (Fin 4 → Nat × List Nat) :=
  if hw : ∀ l, (leafWord h v (wotsLeafAt l p)).isSome then some fun l => (leafWord h v (wotsLeafAt l p)).get (hw l) else none

omit ha in
/-- Few-time part of a signature: edges and path. -/
def ftsEdges (v : CircuitVals) (gd : GoodDigest) : List Node :=
  (List.range 15).flatMap fun r => (List.range (roundL r)).map (edgeOut v (posFin gd.pos) r (gd.owner r) (gd.ch.leaf r) (gd.ch.digits r))
omit ha in
def ftsPath (v : CircuitVals) (gd : GoodDigest) : List Node := (List.range gd.pos.uLog).map fun j => ownerVal v (posFin gd.pos) j (gd.owner 0 / 2 ^ j ^^^ 1)

omit ha in
/-- **Signature of the digest `gd` with salt `r` and the counters and words `x`: circuit values only.** -/
def sigVals (v : CircuitVals) (r : RVal) (gd : GoodDigest) (x : Fin 4 → Nat × List Nat) : ParsedSig :=
  mkSig r (topSib (topRows v) gd.pos.lf3.val) (guardVal v (posFin gd.pos) (gd.owner 14) (gd.ch.leaf 14) (19 - (gd.ch.digits 14).getD 2 0))
    (fun l => [layerOut v (wotsLeafAt 0 gd.pos) (x 0), layerOut v (wotsLeafAt 1 gd.pos) (x 1), layerOut v (wotsLeafAt 2 gd.pos) (x 2),
      layerOut v (wotsLeafAt 3 gd.pos) (x 3)].getD l (layerOut v (wotsLeafAt 3 gd.pos) (x 3)))
    (ftsEdges v gd) (ftsPath v gd)

/-! ### All attempts -/

omit ha in
/-- Digest of trial `i`. -/
def trialDigest (h : Hash) (v : CircuitVals) (r0 : RVal) (msg : Message) (i : Nat) : Option GoodDigest :=
  decodeHMsgTarget (l3CarryOf v) (h (wireHMsg (rAt r0 i) msg))

omit ha in
/-- Trial `i` gives the signature `sig`. -/
def TrialOk (h : Hash) (v : CircuitVals) (r0 : RVal) (msg : Message) (i : Nat) (sig : Sig) : Prop :=
  ∃ gd x, trialDigest h v r0 msg i = some gd ∧ routeWords h v gd.pos = some x ∧ sig = encodeSig (sigVals v (rAt r0 i) gd x)
omit ha in
/-- Trial `i` gives no digest, or a digest with a leaf that finds no word. -/
def TrialBad (h : Hash) (v : CircuitVals) (r0 : RVal) (msg : Message) (i : Nat) : Prop :=
  ∀ gd, trialDigest h v r0 msg i = some gd → routeWords h v gd.pos = none

omit ha in
/-- The lists of failed leaves are right. -/
structure BadOk (h : Hash) (v : CircuitVals) (bad3 : List Nat) (bad2 : List (Nat × Nat)) : Prop where
  three : ∀ p : HTPos, p.lf3.val ∈ bad3 → leafWord h v (wotsLeafAt 3 p) = none
  two : ∀ p : HTPos, (p.lf3.val, p.lf2.val) ∈ bad2 → leafWord h v (wotsLeafAt 2 p) = none

omit ha in
theorem wotsLeafAt_three_congr {p q : HTPos} (e : p.lf3.val = q.lf3.val) : wotsLeafAt 3 p = wotsLeafAt 3 q := by
  rw [wotsLeafAt_three, wotsLeafAt_three, Fin.ext e]
omit ha in
theorem wotsLeafAt_two_congr {p q : HTPos} (e3 : p.lf3.val = q.lf3.val) (e2 : p.lf2.val = q.lf2.val) : wotsLeafAt 2 p = wotsLeafAt 2 q := by
  have ht : ∀ p : HTPos, htTree 2 p.nat = p.lf3.val := fun p => by
    have := p.lt; change p.nat / 2 ^ 28 = _; unfold HTPos.nat; omega
  have : htTree 2 p.nat = htTree 2 q.nat := by rw [ht, ht, e3]
  unfold wotsLeafAt
  exact congrArg₂ (fun (t : TreeN 2) (f : Fin (htN 2)) => (⟨2, t, f⟩ : WotsLeaf)) (Fin.ext this) (Fin.ext e2)

omit ha in
/-- Result of the trials `[a, a + n)` after `rej` failed attempts: the first good trial; or nothing, and then every trial is bad or more than
`REJ_CAP` attempts failed. -/
structure LoopRes (h : Hash) (v : CircuitVals) (r0 : RVal) (msg : Message) (a n rej : Nat) (o : Option Sig) : Prop where
  ofSome : ∀ sig, o = some sig → ∃ i, a ≤ i ∧ i < a + n ∧ TrialOk h v r0 msg i sig ∧ ∀ j, a ≤ j → j < i → TrialBad h v r0 msg j
  ofNone : o = none → (∀ j, a ≤ j → j < a + n → TrialBad h v r0 msg j) ∨
    ∃ S : Finset Nat, REJ_CAP < rej + S.card ∧ ∀ j ∈ S, a ≤ j ∧ j < a + n ∧ TrialBad h v r0 msg j ∧ (trialDigest h v r0 msg j).isSome

omit ha in
/-- A bad trial, then the rest. -/
theorem LoopRes.step {r0 : RVal} {msg : Message} {a n rej rej' : Nat} (ht : TrialBad h v r0 msg a)
    (hr : rej' ≤ rej + if (trialDigest h v r0 msg a).isSome then 1 else 0) {o : Option Sig} (H : LoopRes h v r0 msg (a + 1) n rej' o) :
    LoopRes h v r0 msg a (n + 1) rej o := by
  refine ⟨fun sig e => ?_, fun e => ?_⟩
  swap
  · rcases H.ofNone e with ih | ⟨S, hS, ih⟩
    · refine .inl fun j h1 h2 => ?_
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact ht
      · exact ih j h1 (by omega)
    · refine .inr ?_
      by_cases hs : (trialDigest h v r0 msg a).isSome
      · rw [if_pos hs] at hr
        have hn : a ∉ S := fun hm => by have := (ih _ hm).1; omega
        refine ⟨insert a S, by rw [Finset.card_insert_of_notMem hn]; omega, fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact ⟨le_rfl, by omega, ht, hs⟩
        · obtain ⟨a, b, c⟩ := ih j hj; exact ⟨by omega, by omega, c⟩
      · rw [if_neg hs] at hr
        exact ⟨S, by omega, fun j hj => by obtain ⟨a, b, c⟩ := ih j hj; exact ⟨by omega, by omega, c⟩⟩
  · obtain ⟨i, h1, h2, h3, h4⟩ := H.ofSome sig e
    refine ⟨i, by omega, by omega, h3, fun j a b => ?_⟩
    rcases Nat.eq_or_lt_of_le a with rfl | a
    · exact ht
    · exact h4 j a b

end

end ShrincsGolfCandidate.S2795.Red
