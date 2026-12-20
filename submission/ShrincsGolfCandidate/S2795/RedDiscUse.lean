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

theorem disclosed_edge (pos r ow d i st hst) : Disclosed sd sw (edgeLabel pos r ow d i st hst) ↔
    EdgeK (posU pos.val) (hist sd pos.val) r.val ow.val d.val i.val st := (disclosed_iff _).trans (discK_edge ..)
theorem disclosed_edgeEnd (pos r ow d i) : Disclosed sd sw (edgeEnd pos r ow d i) ↔
    EdgeK (posU pos.val) (hist sd pos.val) r.val ow.val d.val i.val (cap r.val d.val) := (disclosed_iff _).trans (discK_edgeEnd ..)
theorem disclosed_guard (pos ow x st hst) : Disclosed sd sw (guardLabel pos ow x st hst) ↔
    GuardK (posU pos.val) (hist sd pos.val) ow.val x.val st := (disclosed_iff _).trans (discK_guard ..)
/-- Chain values of a hypertree leaf: those at or after the one that its word opened. -/
theorem disclosed_chain (l tree lf ci st hst) : Disclosed sd sw (chainLabel l tree lf ci st hst) ↔
    ∃ ds, sw ⟨l, tree, lf⟩ = some ds ∧ htW l.val - 1 - ds.getD ci.val 0 ≤ st := (disclosed_iff _).trans (discK_chain ..)
/-! ### Owners -/

/-! ### Pair sites with a Merkle output -/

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

end ShrincsGolfCandidate.S2795.Red
