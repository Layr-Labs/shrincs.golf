import ShrincsGolfCandidate.S2795.RedDisc
import ShrincsGolfCandidate.S2795.Security

/-!
# What the disclosed sites mean for an attacker (`RedDiscUse.lean`)

* `covL_of_disclosed`: if every chain value that the signature of a digest would send is disclosed, then the digest is covered.
* Pair sites with a Merkle output have all inputs disclosed or none. The two exceptions are the root of a round-0 owner (only under
  `HalfBad`) and a node of the owner tree (only under `RootBad`). Merged leaves (`bgsMerge`) have a chain output and are not in this list:
  there one known half is possible without `HalfBad`, and costs as much as a chain step.
* A hypertree leaf that signed nothing has an undisclosed message pair.
* `ftsSign_sent`, `openedAt_sent`, `authPath_sent`: the signer sends only `Sent` values.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2795.Security (histAt covL HalfBad RootBad)

variable {sd : List GoodDigest} {sw : Words}

/-! ### Closure properties -/

theorem sent_mono {sd' : List GoodDigest} {sw' : Words} (hd : ∀ g ∈ sd, g ∈ sd') (hw : ∀ w ds, sw w = some ds → sw' w = some ds) {u : Label}
    (h : Sent sd sw u) : Sent sd' sw' u := by
  have his : ∀ w, (sw w).isSome → (sw' w).isSome := fun w h => by
    obtain ⟨ds, e⟩ := Option.isSome_iff_exists.1 h; rw [hw w ds e]; rfl
  cases h with
  | top b => exact .top b
  | edge pos r ow d i st hst h => obtain ⟨c, hc, h⟩ := h; exact .edge pos r ow d i st hst ⟨c, hist_mono hd _ hc, h⟩
  | guard pos ow x st hst h => obtain ⟨c, hc, h⟩ := h; exact .guard pos ow x st hst ⟨c, hist_mono hd _ hc, h⟩
  | tree pos k i hk hi h => obtain ⟨c, hc, h⟩ := h; exact .tree pos k i hk hi ⟨c, hist_mono hd _ hc, h⟩
  | chain l tree lf ci st hst h => obtain ⟨ds, e, h⟩ := h; exact .chain l tree lf ci st hst ⟨ds, hw _ _ e, h⟩
  | path l tree k i hk hi h => obtain ⟨lf, hs, h⟩ := h; exact .path l tree k i hk hi ⟨lf, his _ hs, h⟩

/-- More signatures disclose more. -/
theorem disclosed_mono {sd' : List GoodDigest} {sw' : Words} (hd : ∀ g ∈ sd, g ∈ sd') (hw : ∀ w ds, sw w = some ds → sw' w = some ds)
    (u : Label) (h : Disclosed sd sw u) : Disclosed sd' sw' u := by
  induction h with
  | sent h => exact .sent (sent_mono hd hw h)
  | step s _ ih => exact .step s ih

theorem disclosed_topChild (b : Fin 2) : Disclosed sd sw (.inr (topChild b)) := .sent (.top b)
theorem disclosed_topRootSite : Disclosed sd sw (.inr topRootSite) :=
  .step _ (by rw [parents_topRootSite]; exact forall_pair (disclosed_topChild 0) (disclosed_topChild 1))

theorem disclosed_edge (pos r ow d i st hst) : Disclosed sd sw (edgeLabel pos r ow d i st hst) ↔
    EdgeK (posU pos.val) (hist sd pos.val) r.val ow.val d.val i.val st := (disclosed_iff _).trans (discK_edge ..)
theorem disclosed_edgeEnd (pos r ow d i) : Disclosed sd sw (edgeEnd pos r ow d i) ↔
    EdgeK (posU pos.val) (hist sd pos.val) r.val ow.val d.val i.val (cap r.val d.val) := (disclosed_iff _).trans (discK_edgeEnd ..)
theorem disclosed_guard (pos ow x st hst) : Disclosed sd sw (guardLabel pos ow x st hst) ↔
    GuardK (posU pos.val) (hist sd pos.val) ow.val x.val st := (disclosed_iff _).trans (discK_guard ..)
theorem disclosed_ownerNode (pos k i hk hi) : Disclosed sd sw (.inr (ownerNode pos k i hk hi)) ↔
    TreeK (posU pos.val) (hist sd pos.val) k i := (disclosed_iff _).trans (discK_owner ..)
/-- Chain values of a hypertree leaf: those at or after the one that its word opened. -/
theorem disclosed_chain (l tree lf ci st hst) : Disclosed sd sw (chainLabel l tree lf ci st hst) ↔
    ∃ ds, sw ⟨l, tree, lf⟩ = some ds ∧ htW l.val - 1 - ds.getD ci.val 0 ≤ st := (disclosed_iff _).trans (discK_chain ..)
theorem disclosed_htNode (l tree k i hk hi) : Disclosed sd sw (.inr (htNode l tree k i hk hi)) ↔ NodeK sw l tree k i :=
  (disclosed_iff _).trans (discK_node ..)

/-! ### Owners -/

/-- **The top pair of an owner is disclosed exactly if the owner is `known`.** -/
theorem disclosed_topEdges (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) :
    (∀ u ∈ topEdges pos r ow, Disclosed sd sw u) ↔ known (posU pos.val) (hist sd pos.val) r.val ow.val := by
  refine ⟨fun h => ?_, fun h u hu => (disclosed_iff u).2 (edgeK_tops h u hu)⟩
  exact edgeK_top r.isLt ((disclosed_edgeEnd ..).1 (h _ List.mem_cons_self))
    ((disclosed_edgeEnd ..).1 (h _ (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- **A round-0 root is disclosed exactly if a signature of the neighbour sends it or the owner is `known`.** -/
theorem disclosed_ownerRoot (pos : PosN) (o : Fin (posU pos.val)) : Disclosed sd sw (.inr (ownerRoot pos o)) ↔
    (∃ c ∈ hist sd pos.val, owner (posU pos.val) c 0 ^^^ 1 = o.val) ∨ known (posU pos.val) (hist sd pos.val) 0 o.val :=
  (disclosed_ownerNode pos 0 o.val (Nat.zero_le _) o.isLt).trans (treeK_zero o.isLt)

/-- A position with a signature is a real position. -/
theorem hist_pos {pos : Nat} (h : (hist sd pos).Nonempty) : ∃ p : HTPos, p.nat = pos ∧ hist sd pos = histAt sd p ∧ posU pos = p.U := by
  obtain ⟨_, p, rfl, _⟩ := h
  exact ⟨p, rfl, hist_nat sd p, posU_nat p⟩

theorem halfBad_of_some {pos : Nat} (h : someHalf (posU pos) (hist sd pos)) : HalfBad sd := by
  have hn : (hist sd pos).Nonempty := by
    obtain ⟨o, _, b, _, h⟩ := h
    exact (knownRev_nonempty _ _ (h 0 (by decide))).mono fun _ a => a.1
  obtain ⟨p, _, e1, e2⟩ := hist_pos hn
  rw [e1, e2] at h; exact ⟨p, h⟩

theorem rootBad_of_some {pos : Nat} (h : someRoot (posU pos) (hist sd pos)) : RootBad sd := by
  have hn : (hist sd pos).Nonempty := by
    obtain ⟨o, _, h⟩ := h
    exact (knownRev_nonempty _ _ (h 0 (by decide) 0 (by decide))).mono fun _ a => a.1
  obtain ⟨p, _, e1, e2⟩ := hist_pos hn
  rw [e1, e2] at h; exact ⟨p, h⟩

theorem halfBad_of_rootBad (h : RootBad sd) : HalfBad sd := by
  obtain ⟨p, o, ho, h⟩ := h
  exact ⟨p, o, ho, 0, by decide, h 0 (by decide)⟩

/-- **Without a signature of round-0 owner `o`, chain end `b` on top of it is disclosed exactly if half `b` is `halfKnown`.** -/
theorem disclosed_half (pos : PosN) (o : Fin (posU pos.val)) (b : Fin 2) (hn : ¬ opened (posU pos.val) (hist sd pos.val) 0 o.val) :
    Disclosed sd sw (edgeEnd pos 0 o ⟨0, by decide⟩ ⟨b.val, b.isLt⟩) ↔ halfKnown (posU pos.val) (hist sd pos.val) o.val b.val :=
  (disclosed_edgeEnd ..).trans (halfKnown_iff hn b.isLt)

/-- One half of the top pair of a round-0 owner, without a signature of that owner: `HalfBad`. -/
theorem halfBad_of_half (pos : PosN) (o : Fin (posU pos.val)) (b : Fin 2) (hn : ¬ opened (posU pos.val) (hist sd pos.val) 0 o.val)
    (h : Disclosed sd sw (edgeEnd pos 0 o ⟨0, by decide⟩ ⟨b.val, b.isLt⟩)) : HalfBad sd :=
  halfBad_of_some (someHalf_of_edgeK o.isLt hn b.isLt ((disclosed_edgeEnd ..).1 h))

/-- Both halves, without a signature of that owner: `RootBad`. -/
theorem rootBad_of_both (pos : PosN) (o : Fin (posU pos.val)) (hn : ¬ opened (posU pos.val) (hist sd pos.val) 0 o.val)
    (h : ∀ u ∈ topEdges pos 0 o, Disclosed sd sw u) : RootBad sd :=
  rootBad_of_some (someRoot_of_known o.isLt hn ((disclosed_topEdges pos 0 o).1 h))

/-! ### Pair sites with a Merkle output -/

/-- Sites with at least two inputs and a Merkle output. -/
def MerklePairSite : Site → Prop
  | .bgsNode _ _ _ d _ _ => d.val = 0
  | .bgsMerkle .. | .htLeaf .. | .htH .. => True
  | _ => False

def AllOrNone (sd : List GoodDigest) (sw : Words) (s : Site) : Prop :=
  (∀ u ∈ parents s, Disclosed sd sw u) ∨ ∀ u ∈ parents s, ¬ Disclosed sd sw u

theorem allOrNone_pair {s : Site} {a b : Label} (hp : parents s = [a, b]) (h : Disclosed sd sw a ↔ Disclosed sd sw b) : AllOrNone sd sw s := by
  unfold AllOrNone; rw [hp]
  by_cases ha : Disclosed sd sw a
  · exact .inl (forall_pair ha (h.1 ha))
  · exact .inr (forall_pair ha fun hb => ha (h.2 hb))

theorem allOrNone_htLeaf (l tree lf) : AllOrNone sd sw (.htLeaf l tree lf) := by
  by_cases hs : (sw ⟨l, tree, lf⟩).isSome
  · exact .inl fun u hu => (disclosed_iff u).2 (chainK_ends hs u hu)
  · refine .inr fun u hu h => hs ?_
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hu
    obtain ⟨ds, e, _⟩ := (disclosed_chain ..).1 h
    rw [e]; rfl

theorem nodeK_sib {l : Fin 4} {tree : TreeN l.val} {k i j : Nat} (hk : k < htHeight l.val) (hp : i / 2 = j / 2) (h : NodeK sw l tree k i) :
    NodeK sw l tree k j := by
  rcases h with h | ⟨lf, hs, hl, e⟩
  · exact .inl h
  · refine .inr ⟨lf, hs, hl, ?_⟩
    have e2 : leafIdx l.val lf.val / 2 ^ (k - shallow l.val lf.val) / 2 = i / 2 := by
      rcases e with e | ⟨_, e⟩
      · rw [e]
      · exact ((sib_iff _ _).1 e).1
    by_cases e' : leafIdx l.val lf.val / 2 ^ (k - shallow l.val lf.val) = j
    · exact .inl e'
    · exact .inr ⟨hk, (sib_iff _ _).2 ⟨by omega, e'⟩⟩

theorem allOrNone_htH (l tree k i) : AllOrNone sd sw (.htH l tree k i) := by
  refine allOrNone_pair rfl ?_
  rw [disclosed_htNode, disclosed_htNode]
  exact ⟨nodeK_sib k.isLt (by omega), nodeK_sib k.isLt (by omega)⟩

/-- A node of the owner tree with one disclosed child only: `RootBad`. -/
theorem allOrNone_bgsMerkle (hR : ¬ RootBad sd) (pos k i) : AllOrNone sd sw (.bgsMerkle pos k i) := by
  refine allOrNone_pair rfl ?_
  rw [disclosed_ownerNode, disclosed_ownerNode]
  have hU : ∀ j, j < 2 ^ (posULog pos.val - k.val) → j * 2 ^ k.val < posU pos.val := fun j hj => by
    have hk := k.isLt
    calc j * 2 ^ k.val < 2 ^ (posULog pos.val - k.val) * 2 ^ k.val := Nat.mul_lt_mul_of_pos_right hj (by positivity)
      _ = posU pos.val := by rw [← pow_add, Nat.sub_add_cancel (by omega)]; rfl
  have e : 2 ^ (posULog pos.val - k.val) = 2 * 2 ^ (posULog pos.val - 1 - k.val) := by rw [← pow_succ']; congr 1; omega
  have hi := i.isLt
  exact ⟨fun h => (treeK_pair (hU _ (by omega)) (by omega) h).resolve_right fun a => hR (rootBad_of_some a),
    fun h => (treeK_pair (hU _ (by omega)) (by omega) h).resolve_right fun a => hR (rootBad_of_some a)⟩

/-- A round-0 root with one disclosed input only: `HalfBad`. -/
theorem allOrNone_ownerRoot (hH : ¬ HalfBad sd) (pos : PosN) (o : Fin (posU pos.val)) : AllOrNone sd sw (ownerRoot pos o) := by
  refine allOrNone_pair rfl ((disclosed_edgeEnd ..).trans (Iff.trans ?_ (disclosed_edgeEnd ..).symm))
  exact ⟨fun h => (edgeK_top_pair o.isLt Nat.two_pos Nat.one_lt_two h).resolve_right fun a => hH (halfBad_of_some a),
    fun h => (edgeK_top_pair o.isLt Nat.one_lt_two Nat.two_pos h).resolve_right fun a => hH (halfBad_of_some a)⟩

theorem bgsNode_root {pos r ow d i hr} (hd : d.val = 0) : ∃ o, Site.bgsNode pos r ow d i hr = ownerRoot pos o := by
  obtain rfl : r = 0 := Fin.ext (by rcases hr with hr | hr; exacts [hr, absurd hd hr])
  obtain rfl : d = ⟨0, by decide⟩ := Fin.ext hd
  obtain rfl : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; change i.val < 1 at this; change i.val = 0; omega)
  exact ⟨ow, rfl⟩

/-- **All inputs or none**, for every pair site with a Merkle output. -/
theorem merklePairSite_all_or_none (hH : ¬ HalfBad sd) (s : Site) (hs : MerklePairSite s) : AllOrNone sd sw s := by
  cases s with
  | bgsNode pos r ow d i hr => obtain ⟨o, e⟩ := bgsNode_root (pos := pos) (ow := ow) (i := i) (hr := hr) hs; rw [e]; exact allOrNone_ownerRoot hH pos o
  | bgsMerkle pos k i => exact allOrNone_bgsMerkle (fun h => hH (halfBad_of_rootBad h)) pos k i
  | htLeaf l tree lf => exact allOrNone_htLeaf l tree lf
  | htH l tree k i => exact allOrNone_htH l tree k i
  | bgsGuard | bgsMerge | bgsEdge | htF => exact hs.elim

/-- Under `¬ RootBad` only the round-0 roots can have exactly one disclosed input. -/
theorem merklePairSite_or_root (hR : ¬ RootBad sd) (s : Site) (hs : MerklePairSite s) : AllOrNone sd sw s ∨ ∃ pos o, s = ownerRoot pos o := by
  cases s with
  | bgsNode pos r ow d i hr => obtain ⟨o, e⟩ := bgsNode_root (pos := pos) (ow := ow) (i := i) (hr := hr) hs; exact .inr ⟨pos, o, e⟩
  | bgsMerkle pos k i => exact .inl (allOrNone_bgsMerkle hR pos k i)
  | htLeaf l tree lf => exact .inl (allOrNone_htLeaf l tree lf)
  | htH l tree k i => exact .inl (allOrNone_htH l tree k i)
  | bgsGuard | bgsMerge | bgsEdge | htF => exact hs.elim

/-! ### What a target needs is covered -/

theorem gd_owner_lt (g : GoodDigest) {r : Nat} (hr : r < 15) : g.owner r < nOwners (posU (posFin g.pos).val) r := by
  have e : posU (posFin g.pos).val = g.pos.U := posU_nat g.pos
  rw [e]; exact owner_lt_nOwners (by unfold HTPos.U; positivity) g.ch r hr

theorem gd_owner_last (g : GoodDigest) : g.owner 14 < 512 := lt_of_lt_of_eq (gd_owner_lt g (r := 14) (by decide)) (nOwners_last _)
theorem gd_owner_zero (g : GoodDigest) : g.owner 0 < 2 ^ posULog (posFin g.pos).val :=
  lt_of_lt_of_eq (gd_owner_lt g (r := 0) (by decide)) (nOwners_zero _)
theorem gd_owner_eq (g : GoodDigest) (r : Nat) : owner (posU (posFin g.pos).val) g.ch r = g.owner r := by
  rw [show posU (posFin g.pos).val = g.pos.U from posU_nat g.pos]; rfl

/-- Edge value that the signature of `g` sends at level `d` of round `r`. -/
def needEdge (g : GoodDigest) (r : Fin 15) (d : Fin (roundL r.val)) : Label :=
  edgeLabel (posFin g.pos) r ⟨g.owner r.val, gd_owner_lt g r.isLt⟩ d
    ⟨g.ch.leaf r.val / 2 ^ (roundL r.val - 1 - d.val) ^^^ 1, sib_lt d.isLt (choice_leaf_lt g.ch r.isLt)⟩
    (cap r.val d.val - g.ch.digit r.val d.val) (Nat.sub_le _ _)
/-- Guard value that the signature of `g` sends. -/
def needGuard (g : GoodDigest) : Label :=
  guardLabel (posFin g.pos) ⟨g.owner 14, gd_owner_last g⟩ ⟨g.ch.leaf 14, choice_leaf_lt g.ch (by decide)⟩
    (19 - g.ch.digit 14 2) (Nat.sub_le _ _)

/-- **Key step of the extraction**: if every chain value that the signature of `g` would send is disclosed, then `g` is covered. -/
theorem covL_of_disclosed (g : GoodDigest) (he : ∀ r d, Disclosed sd sw (needEdge g r d)) (hg : Disclosed sd sw (needGuard g)) : covL sd g := by
  have e1 : hist sd (posFin g.pos).val = histAt sd g.pos := hist_nat sd g.pos
  have e2 : posU (posFin g.pos).val = g.pos.U := posU_nat g.pos
  have h : covered (posU (posFin g.pos).val) (hist sd (posFin g.pos).val) g.ch := by
    refine covered_of_needsK (fun c r hr d => digit_le c hr d) ⟨fun r hr d hd => ?_, ?_⟩
    · rw [gd_owner_eq, show roundL r - (d + 1) = roundL r - 1 - d by omega]; exact (disclosed_edge ..).1 (he ⟨r, hr⟩ ⟨d, hd⟩)
    · rw [gd_owner_eq]; exact (disclosed_guard ..).1 hg
  rw [e1, e2] at h; exact h

/-! ### The signer sends only `Sent` values -/

theorem sent_needEdge {g : GoodDigest} (hg : g ∈ sd) (r : Fin 15) (d : Fin (roundL r.val)) : Sent sd sw (needEdge g r d) := by
  refine .edge _ _ _ _ _ _ _ ⟨g.ch, ⟨g.pos, rfl, hg⟩, gd_owner_eq g r.val, ?_, rfl⟩
  dsimp only; rw [show roundL r.val - (d.val + 1) = roundL r.val - 1 - d.val by omega]

theorem sent_needGuard {g : GoodDigest} (hg : g ∈ sd) : Sent sd sw (needGuard g) :=
  .guard _ _ _ _ _ ⟨g.ch, ⟨g.pos, rfl, hg⟩, gd_owner_eq g 14, rfl, rfl⟩

/-- Few-time part of the signature of `g`: guard value, edges, path. -/
theorem ftsSign_sent {h : Hash} {v : CircuitVals} (ha : SiteAgrees h v) (sk : BitVec 128) {g : GoodDigest} (hg : g ∈ sd)
    (hs : GuardStarts h sk v (posFin g.pos)) :
    (∃ u, Sent sd sw u ∧ labelNode v u = (evalWithAnswerFn h (ftsSignM sk g)).2.1) ∧
    (∀ x ∈ (evalWithAnswerFn h (ftsSignM sk g)).2.2.1, ∃ u, Sent sd sw u ∧ labelNode v u = x) ∧
    ∀ x ∈ (evalWithAnswerFn h (ftsSignM sk g)).2.2.2, ∃ u, Sent sd sw u ∧ labelNode v u = x := by
  rw [eval_ftsSignM ha sk g hs]
  refine ⟨⟨needGuard g, sent_needGuard hg, ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
  · dsimp only; unfold guardVal; rw [dif_pos ⟨gd_owner_last g, choice_leaf_lt g.ch (by decide), Nat.sub_le _ _⟩]; rfl
  · obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
    have hr := List.mem_range.1 hr
    have hd := List.mem_range.1 hd
    refine ⟨needEdge g ⟨r, hr⟩ ⟨d, hd⟩, sent_needEdge hg _ _, ?_⟩
    unfold edgeOut; rw [dif_pos ⟨hr, gd_owner_lt g hr, hd⟩]
    unfold edgeVal; rw [dif_pos ⟨sib_lt hd (choice_leaf_lt g.ch hr), Nat.sub_le _ _⟩]; rfl
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    have hk := List.mem_range.1 hk
    have eL : posULog (posFin g.pos).val = g.pos.uLog := posULog_nat g.pos
    have ho : g.owner 0 < 2 ^ posULog (posFin g.pos).val := gd_owner_zero g
    have hi : g.owner 0 / 2 ^ k ^^^ 1 < 2 ^ (posULog (posFin g.pos).val - k) := by
      have e : 2 ^ (posULog (posFin g.pos).val - k) = 2 * 2 ^ (posULog (posFin g.pos).val - k - 1) := by rw [← pow_succ']; congr 1; omega
      have h1 : g.owner 0 / 2 ^ k < 2 ^ (posULog (posFin g.pos).val - k) := by
        apply Nat.div_lt_of_lt_mul; rw [← pow_add]; rwa [show k + (posULog (posFin g.pos).val - k) = posULog (posFin g.pos).val by omega]
      rw [e] at h1 ⊢; exact xor_one_lt h1
    refine ⟨_, .tree (posFin g.pos) k _ (by omega) hi ⟨g.ch, ⟨g.pos, rfl, hg⟩, by rw [gd_owner_eq]⟩, ?_⟩
    unfold ownerVal; rw [dif_pos ⟨by omega, hi⟩]

/-- Chain values that a hypertree leaf opens. -/
theorem openedAt_sent (v : CircuitVals) {l : Fin 4} {tree : TreeN l.val} {lf : Fin (htN l.val)} {ds : List Nat} (hw : sw ⟨l, tree, lf⟩ = some ds) :
    ∀ x ∈ openedAt v l tree lf ds, ∃ u, Sent sd sw u ∧ labelNode v u = x := by
  intro x hx
  obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
  exact ⟨_, .chain l tree lf c _ _ ⟨ds, hw, rfl⟩, rfl⟩

theorem leafIdx_div_lt {l lf : Nat} (hf : lf < htN l) : ∀ j, shallow l lf + j < htHeight l → leafIdx l lf / 2 ^ j < htWidth l (shallow l lf + j)
  | 0, _ => by simpa using leafIdx_lt hf
  | j + 1, hj => by
    have h1 := leafIdx_div_lt hf j (by omega)
    rw [htWidth_eq (by omega)] at h1
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact htCalls_le_width (k := shallow l lf + j) (by omega)

/-- The whole path of a signed leaf, the carried node and the top node included. -/
theorem authPath_sent (v : CircuitVals) {l : Fin 4} {tree : TreeN l.val} {lf : Fin (htN l.val)} (hw : (sw ⟨l, tree, lf⟩).isSome) :
    ∀ x ∈ authPath ((List.range (htHeight l.val)).map (htRow v l tree)) l.val lf.val, ∃ u, Sent sd sw u ∧ labelNode v u = x := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hj' : j < htHeight l.val - shallow l.val lf.val := by simpa [authPath] using hj
  have e := authPath_getD (v := v) l tree lf.isLt hj'
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at e
  have hi : leafIdx l.val lf.val / 2 ^ j ^^^ 1 < htWidth l.val (shallow l.val lf.val + j) := by
    have := leafIdx_div_lt lf.isLt j (by omega)
    rw [htWidth_eq (by omega)] at this ⊢; exact xor_one_lt this
  refine ⟨_, .path l tree (shallow l.val lf.val + j) _ (by omega) hi ⟨lf, hw, Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left]⟩, ?_⟩
  rw [e]; exact (htVal_eq l tree _ hi).symm

/-! ### Signed pairs -/

/-- `sw` holds exactly the leaves on the routes of `sd`. -/
structure SignedConsistent (sd : List GoodDigest) (sw : Words) : Prop where
  ofDigest : ∀ g ∈ sd, ∀ l : Fin 4, (sw (wotsLeafAt l g.pos)).isSome
  toDigest : ∀ w, (sw w).isSome → ∃ g ∈ sd, w = wotsLeafAt w.l g.pos
  valid : ∀ w ds, sw w = some ds → WotsOK w.l.val ds

/-- A leaf is determined by its layer and by what it signs. -/
theorem below_inj {w w' : WotsLeaf} (hl : w.l = w'.l) (h : w.below = w'.below) : w = w' := by
  obtain ⟨l, t, f⟩ := w
  obtain ⟨l', t', f'⟩ := w'
  obtain rfl : l = l' := hl
  have h1 := lt_of_lt_of_le f.isLt (htN_le_pow l.val l.isLt)
  have h2 := lt_of_lt_of_le f'.isLt (htN_le_pow l.val l.isLt)
  have h : t.val * 2 ^ htHeight l.val + f.val = t'.val * 2 ^ htHeight l.val + f'.val := h
  have hp : 0 < 2 ^ htHeight l.val := by positivity
  have e1 : t.val = t'.val := by
    have := congrArg (· / 2 ^ htHeight l.val) h
    simpa only [Nat.mul_comm _ (2 ^ htHeight l.val), Nat.mul_add_div hp, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, Nat.add_zero] using this
  have e2 : f.val = f'.val := by rw [e1] at h; omega
  rw [Fin.ext e1, Fin.ext e2]

/-- **The pair that a leaf signs is disclosed exactly if the leaf signed.** -/
theorem disclosed_msgChild (hc : SignedConsistent sd sw) (w : WotsLeaf) (b : Fin 2) : Disclosed sd sw (.inr (msgChild w b)) ↔ (sw w).isSome := by
  have hb := b.isLt
  unfold msgChild
  split_ifs with h0
  · have h16 := posULog_ge w.below
    rw [disclosed_ownerNode]; dsimp only
    constructor
    · intro h
      have hU : b.val * 2 ^ (posULog w.below - 1) < posU w.below := by
        calc _ < 2 * 2 ^ (posULog w.below - 1) := Nat.mul_lt_mul_of_pos_right hb (by positivity)
          _ = posU w.below := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]; rfl
      obtain ⟨c, p, hp, hm⟩ := h.nonempty hU
      have : wotsLeafAt 0 p = w := below_inj (Fin.ext h0.symm) ((below_wotsLeafAt_zero p).trans hp)
      rw [← this]; exact hc.ofDigest _ hm 0
    · intro h
      obtain ⟨g, hg, e⟩ := hc.toDigest w h
      have hl : w.l = 0 := Fin.ext h0
      have hp : g.pos.nat = w.below := by rw [e, hl, below_wotsLeafAt_zero]
      refine .inl ⟨g.ch, ⟨g.pos, hp, hg⟩, ?_⟩
      have h2 : owner (posU w.below) g.ch 0 / 2 ^ (posULog w.below - 1) < 2 := by
        apply Nat.div_lt_of_lt_mul
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        exact Nat.mod_lt _ (by unfold posU; positivity)
      generalize owner (posU w.below) g.ch 0 / 2 ^ (posULog w.below - 1) = q at h2 ⊢
      by_cases e' : q = b.val
      · exact .inl e'
      · exact .inr ((sib_iff _ _).2 ⟨by omega, e'⟩)
  · have hl := w.l.isLt
    obtain ⟨m, hm⟩ : ∃ m, w.l.val = m + 1 := ⟨w.l.val - 1, by omega⟩
    have hwl : w.l = ⟨m + 1, by omega⟩ := Fin.ext hm
    rw [disclosed_htNode]
    constructor
    · rintro (⟨h, _⟩ | ⟨lf, hs, _⟩)
      · dsimp only at h; omega
      · obtain ⟨g, hg, e⟩ := hc.toDigest _ hs
        have e1 : w.below = htTree (w.l.val - 1) g.pos.nat := congrArg (fun x : WotsLeaf => x.tree.val) e
        have : wotsLeafAt w.l g.pos = w := by
          refine below_inj rfl ?_
          rw [e1, hm, Nat.add_sub_cancel, hwl]; exact below_wotsLeafAt_succ g.pos (by omega)
        rw [← this]; exact hc.ofDigest g hg w.l
    · intro h
      obtain ⟨g, hg, e⟩ := hc.toDigest w h
      have hs := hc.ofDigest g hg ⟨w.l.val - 1, by omega⟩
      have e1 : w.below = htTree (w.l.val - 1) g.pos.nat := by
        rw [e, hwl, below_wotsLeafAt_succ g.pos (by omega)]; rfl
      have key : ∀ (t : TreeN (w.l.val - 1)), t.val = htTree (w.l.val - 1) g.pos.nat →
          NodeK sw ⟨w.l.val - 1, by omega⟩ t (htHeight (w.l.val - 1) - 1) b.val := by
        intro t ht
        rw [show t = ⟨htTree (w.l.val - 1) g.pos.nat, htTree_lt (by omega) g.pos.nat_lt⟩ from Fin.ext ht]
        have hf := HTPos.leafAt_lt g.pos (l := w.l.val - 1) (by omega)
        have hh := htHeight_cases (w.l.val - 1)
        have hsh := shallow_le (w.l.val - 1) (g.pos.leafAt (w.l.val - 1))
        refine .inr ⟨⟨_, hf⟩, hs, by dsimp only; omega, ?_⟩
        have h2 := leafIdx_div_lt hf (htHeight (w.l.val - 1) - 1 - shallow (w.l.val - 1) (g.pos.leafAt (w.l.val - 1))) (by omega)
        rw [Nat.add_sub_cancel' (by omega), htWidth_top] at h2
        dsimp only
        generalize leafIdx (w.l.val - 1) (g.pos.leafAt (w.l.val - 1)) / _ = q at h2 ⊢
        by_cases e' : q = b.val
        · exact .inl e'
        · exact .inr ⟨by omega, (sib_iff _ _).2 ⟨by omega, e'⟩⟩
      exact key _ e1

/-- The lowest path node of a signed leaf. -/
theorem disclosed_auth0Site {w : WotsLeaf} (h : (sw w).isSome) : Disclosed sd sw (.inr (auth0Site w)) :=
  (disclosed_htNode ..).2 (.inr ⟨w.leaf, h, le_rfl, .inr ⟨shallow_lt _ _, by rw [Nat.sub_self, pow_zero, Nat.div_one]⟩⟩)

end ShrincsGolfCandidate.S2795.Red
