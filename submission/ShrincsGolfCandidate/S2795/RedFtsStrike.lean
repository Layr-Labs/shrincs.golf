import ShrincsGolfCandidate.S2795.RedFts

/-!
# Kinds of strikes, and strong unforgeability of the few-time part (`RedFtsStrike.lean`)

* `IsStrike.kind`: the five kinds of few-time strikes, told apart by what is disclosed at the site.
* `IsStrike.call`: at a doubled (hypertree) node, which of the two calls is the strike. Few-time nodes are hashed once.
* `ftsVerify_strong`: without a strike the few-time part of a signature is the one that the signer makes for the same digest.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2795.Security (covL HalfBad RootBad)

variable {h : Hash} {v : CircuitVals} {sd : List GoodDigest} {sw : Words} {Q : Query → Prop} {pos : PosN} {s : Site} {xs : List Node}

/-! ### Kinds -/

/-- Some inputs of `s` are disclosed, some are not. -/
def PartIn (sd : List GoodDigest) (sw : Words) (s : Site) : Prop := (∃ u ∈ parents s, Disclosed sd sw u) ∧ ∃ u ∈ parents s, ¬ Disclosed sd sw u

/-- Pair sites with a chain output: merged leaves and the nodes inside an owner. -/
def ChainPair : Site → Prop
  | .bgsMerge .. => True
  | .bgsNode _ _ _ d _ _ => d.val ≠ 0
  | _ => False

theorem siteRed_chainPair (hs : ChainPair s) : siteRed s = chainNodeOf := by
  cases s <;> first | rfl | exact hs.elim | exact if_neg fun a => hs a.2

/-- The inputs of such a site are two chain ends, so their values are chain outputs too. -/
theorem parents_chainPair (hs : ChainPair s) : ∀ u ∈ parents s, ∃ pos r ow d i, u = edgeEnd pos r ow d i := by
  cases s <;> first | exact hs.elim | skip
  all_goals
    intro u hu
    simp only [parents, topEdges, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> exact ⟨_, _, _, _, _, rfl⟩

/-- What the site bill pays for. `part` needs no bad event; `half` and `root` do. -/
inductive StrikeKind (v : CircuitVals) (sd : List GoodDigest) (sw : Words) : Site → List Node → Prop
  /-- All inputs are disclosed, and the call has other inputs. -/
  | second {s : Site} {xs : List Node} (hd : ∀ u ∈ parents s, Disclosed sd sw u) (hx : xs ≠ (parents s).map (labelNode v)) : StrikeKind v sd sw s xs
  /-- No input is disclosed. -/
  | hidden {s : Site} {xs : List Node} (hd : ∀ u ∈ parents s, ¬ Disclosed sd sw u) : StrikeKind v sd sw s xs
  /-- A pair with one known half and a chain output. -/
  | part {s : Site} {xs : List Node} (hs : ChainPair s) (hd : PartIn sd sw s) : StrikeKind v sd sw s xs
  /-- A round-0 root with one known half. -/
  | half {xs : List Node} (pos : PosN) (o : Fin (posU pos.val)) (hd : PartIn sd sw (ownerRoot pos o)) (hH : HalfBad sd) : StrikeKind v sd sw (ownerRoot pos o) xs
  /-- A node of the owner tree with one known child. -/
  | root {xs : List Node} (pos : PosN) (k : Fin (posULog pos.val - 1)) (i : Fin (2 ^ (posULog pos.val - 1 - k.val))) (hd : PartIn sd sw (.bgsMerkle pos k i)) (hR : RootBad sd) : StrikeKind v sd sw (.bgsMerkle pos k i) xs

theorem partIn_of_not (h : ¬ AllOrNone sd sw s) : PartIn sd sw s := by
  unfold AllOrNone at h
  push Not at h
  exact ⟨h.2, h.1⟩

theorem allOrNone_single {u : Label} (hp : parents s = [u]) : AllOrNone sd sw s := by
  unfold AllOrNone; rw [hp]
  by_cases h : Disclosed sd sw u
  · exact .inl fun w hw => by rwa [List.mem_singleton.1 hw]
  · exact .inr fun w hw => by rwa [List.mem_singleton.1 hw]

/-- **Every few-time strike has one of the five kinds.** -/
theorem IsStrike.kind (hs : ftsPos s = some pos) (a : IsStrike h v sd sw Q s xs) : StrikeKind v sd sw s xs := by
  by_cases hA : AllOrNone sd sw s
  · rcases hA with hd | hd
    · exact .second hd fun hx => a.bad ⟨hx, hd⟩
    · exact .hidden hd
  have hp := partIn_of_not hA
  cases s with
  | bgsGuard | bgsEdge => exact absurd (allOrNone_single rfl) hA
  | bgsMerge => exact .part trivial hp
  | bgsNode pos r ow d i hr =>
    by_cases hd : d.val = 0
    · obtain ⟨o, e⟩ := bgsNode_root (pos := pos) (ow := ow) (i := i) (hr := hr) hd
      rw [e] at hp hA ⊢
      exact .half pos o hp (by by_contra hH; exact hA (allOrNone_ownerRoot hH pos o))
    · exact .part hd hp
  | bgsMerkle pos k i => exact .root pos k i hp (by by_contra hR; exact hA (allOrNone_bgsMerkle hR pos k i))
  | htF | htLeaf | htH => cases hs

/-- Other inputs make another query: no two sent values share one. -/
theorem IsStrike.query_ne (a : IsStrike h v sd sw Q s xs) (hx : xs ≠ (parents s).map (labelNode v)) : siteQuery s xs ≠ canonicalQuery v s := fun e =>
  hx (siteQuery_inj (a.len.trans (parents_length s)) ((List.length_map _).trans (parents_length s)) e).2

/-- A few-time strike is one call, and its answer gives the honest node. -/
theorem IsStrike.single (hs : ftsPos s = some pos) (a : IsStrike h v sd sw Q s xs) :
    Q (siteQuery s xs) ∧ siteRed s (h (siteQuery s xs)) = labelNode v (.inr s) := by
  have b := a.hit
  rw [siteExtra_fts hs, matchesSite, if_neg (ne_topRoot_fts hs)] at b
  exact ⟨a.first, b⟩

/-- **Which call strikes at a doubled node.** The first one, if it has the honest inputs (not all disclosed) or gives all 256 bits of the honest
first answer from other inputs; else the second one, from a wrong first answer. -/
theorem IsStrike.call (a : IsStrike h v sd sw Q s xs) (h1 : siteExtra s = 1) :
    (Q (siteQuery s xs) ∧ xs = (parents s).map (labelNode v) ∧ ∃ u ∈ parents s, ¬ Disclosed sd sw u) ∨
    (Q (siteQuery s xs) ∧ xs ≠ (parents s).map (labelNode v) ∧ h (siteQuery s xs) = callAns v s 0) ∨
    ∃ x, x ≠ callAns v s 0 ∧ Q (siteRepQuery s 0 x) ∧ matchesSite v s (h (siteRepQuery s 0 x)) := by
  by_cases hx : xs = (parents s).map (labelNode v)
  · refine .inl ⟨a.first, hx, ?_⟩
    by_contra hd
    push Not at hd
    exact a.bad ⟨hx, hd⟩
  by_cases hc : h (siteQuery s xs) = callAns v s 0
  · exact .inr (.inl ⟨a.first, hx, hc⟩)
  have b := a.hit
  rw [h1] at b
  exact .inr (.inr ⟨_, hc, a.rep 0 (by omega), b⟩)

/-! ### Strong unforgeability -/

theorem edgeOff_list : (List.range 15).flatMap (fun r => (List.range (roundL r)).map fun d => ftsEdgeOff r + d) = List.range 46 := by decide +kernel

/-- Few-time part of a parsed signature: guard value, edges, path. -/
def ftsPart (g : GoodDigest) (p : ParsedSig) : Node × List Node × List Node :=
  (p.guard, (List.range 46).map fun i => p.chainLike (1 + i), (List.range g.pos.uLog).map p.node)

/-- **Few-time extraction, strong form.** If the verifier's few-time part ends in the honest top pair, then one of its calls is a strike; or the
signed digests cover `g`, and the few-time part is exactly what the signer makes for `g`. -/
theorem ftsVerify_strong (ha : SiteAgrees h v) (sk : BitVec 128) (g : GoodDigest) (hs : GuardStarts h sk v (posFin g.pos)) (p : ParsedSig)
    (ho : evalWithAnswerFn h (ftsVerifyM g p) = (evalWithAnswerFn h (ftsSignM sk g)).1) :
    FtsStrike h v sd sw (· ∈ asked h (ftsVerifyM g p)) (posFin g.pos) ∨ covL sd g ∧ ftsPart g p = (evalWithAnswerFn h (ftsSignM sk g)).2 := by
  rw [eval_ftsSignM ha sk g hs] at ho ⊢
  refine (ftsVerify_extract g p (by rw [ho, msgPair_zero])).imp id fun ⟨hc, hg, he, hp⟩ => ⟨hc, ?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change p.guard = _
    rw [hg]; unfold guardVal; rw [dif_pos ⟨gd_owner_last g, choice_leaf_lt g.ch (by decide), Nat.sub_le _ _⟩]; rfl
  · change (List.range 46).map (fun i => p.chainLike (1 + i)) = _
    rw [← edgeOff_list, List.map_flatMap]
    dsimp only
    simp only [List.flatMap_def]
    congr 1
    refine List.map_congr_left fun r hr => ?_
    have hr := List.mem_range.1 hr
    rw [List.map_map]
    refine List.map_congr_left fun d hd => ?_
    have hd := List.mem_range.1 hd
    have e := he ⟨r, hr⟩ ⟨d, hd⟩
    dsimp only at e
    rw [Function.comp_apply, ← Nat.add_assoc, e]
    unfold edgeOut; rw [dif_pos ⟨hr, gd_owner_lt g hr, hd⟩]
    unfold edgeVal; rw [dif_pos ⟨sib_lt hd (choice_leaf_lt g.ch hr), Nat.sub_le _ _⟩]; rfl
  · refine List.map_congr_left fun j hj => ?_
    obtain ⟨h1, h2, e⟩ := hp j (List.mem_range.1 hj)
    exact (ownEq_iff h1 h2).1 ⟨h1, h2, e⟩

/-- A second, different few-time part for the same digest, signed or not, gives a strike. -/
theorem fts_second (ha : SiteAgrees h v) (sk : BitVec 128) (g : GoodDigest) (hs : GuardStarts h sk v (posFin g.pos)) (p : ParsedSig)
    (ho : evalWithAnswerFn h (ftsVerifyM g p) = (evalWithAnswerFn h (ftsSignM sk g)).1) (hne : ftsPart g p ≠ (evalWithAnswerFn h (ftsSignM sk g)).2) :
    FtsStrike h v sd sw (· ∈ asked h (ftsVerifyM g p)) (posFin g.pos) := (ftsVerify_strong ha sk g hs p ho).resolve_right fun a => hne a.2

end ShrincsGolfCandidate.S2795.Red
