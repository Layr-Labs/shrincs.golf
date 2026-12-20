-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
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

/-! ### Owners -/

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

/-! ### Pair sites with a Merkle output -/

def AllOrNone (sd : List GoodDigest) (sw : Words) (s : Site) : Prop :=
  (∀ u ∈ parents s, Disclosed sd sw u) ∨ ∀ u ∈ parents s, ¬ Disclosed sd sw u

theorem allOrNone_pair {s : Site} {a b : Label} (hp : parents s = [a, b]) (h : Disclosed sd sw a ↔ Disclosed sd sw b) : AllOrNone sd sw s := by
  unfold AllOrNone; rw [hp]
  by_cases ha : Disclosed sd sw a
  · exact .inl (forall_pair ha (h.1 ha))
  · exact .inr (forall_pair ha fun hb => ha (h.2 hb))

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

theorem leafIdx_div_lt {l lf : Nat} (hf : lf < htN l) : ∀ j, shallow l lf + j < htHeight l → leafIdx l lf / 2 ^ j < htWidth l (shallow l lf + j)
  | 0, _ => by simpa using leafIdx_lt hf
  | j + 1, hj => by
    have h1 := leafIdx_div_lt hf j (by omega)
    rw [htWidth_eq (by omega)] at h1
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact htCalls_le_width (k := shallow l lf + j) (by omega)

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

end ShrincsGolfCandidate.S2795.Red
