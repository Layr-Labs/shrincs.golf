import ShrincsGolfCandidate.S2795.RedDisc
import ShrincsGolfCandidate.S2795.Security
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Red
open ShrincsGolf ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2795.Security (histAt covL HalfBad RootBad)
variable {sd : List GoodDigest} {sw : Words}
def MerklePairSite : Site → Prop
  | .bgsNode _ _ _ d _ _ => d.val = 0
  | .bgsMerkle .. | .htLeaf .. | .htH .. => True
  | _ => False
def AllOrNone (sd : List GoodDigest) (sw : Words) (s : Site) : Prop :=
  (∀ u ∈ parents s, Disclosed sd sw u) ∨ ∀ u ∈ parents s, ¬ Disclosed sd sw u
theorem gd_owner_lt (g : GoodDigest) {r : Nat} (hr : r < 15) : g.owner r < nOwners (posU (posFin g.pos).val) r := by
  have e : posU (posFin g.pos).val = g.pos.U := posU_nat g.pos
  rw [e]; exact owner_lt_nOwners (by unfold HTPos.U; positivity) g.ch r hr
theorem gd_owner_last (g : GoodDigest) : g.owner 14 < 512 := lt_of_lt_of_eq (gd_owner_lt g (r := 14) (by decide)) (nOwners_last _)
theorem gd_owner_zero (g : GoodDigest) : g.owner 0 < 2 ^ posULog (posFin g.pos).val :=
  lt_of_lt_of_eq (gd_owner_lt g (r := 0) (by decide)) (nOwners_zero _)
def needEdge (g : GoodDigest) (r : Fin 15) (d : Fin (roundL r.val)) : Label :=
  edgeLabel (posFin g.pos) r ⟨g.owner r.val, gd_owner_lt g r.isLt⟩ d
    ⟨g.ch.leaf r.val / 2 ^ (roundL r.val - 1 - d.val) ^^^ 1, sib_lt d.isLt (choice_leaf_lt g.ch r.isLt)⟩
    (cap r.val d.val - g.ch.digit r.val d.val) (Nat.sub_le _ _)
def needGuard (g : GoodDigest) : Label :=
  guardLabel (posFin g.pos) ⟨g.owner 14, gd_owner_last g⟩ ⟨g.ch.leaf 14, choice_leaf_lt g.ch (by decide)⟩
    (19 - g.ch.digit 14 2) (Nat.sub_le _ _)
theorem leafIdx_div_lt {l lf : Nat} (hf : lf < htN l) : ∀ j, shallow l lf + j < htHeight l → leafIdx l lf / 2 ^ j < htWidth l (shallow l lf + j)
  | 0, _ => by simpa using leafIdx_lt hf
  | j + 1, hj => by
    have h1 := leafIdx_div_lt hf j (by omega)
    rw [htWidth_eq (by omega)] at h1
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact htCalls_le_width (k := shallow l lf + j) (by omega)
structure SignedConsistent (sd : List GoodDigest) (sw : Words) : Prop where
  ofDigest : ∀ g ∈ sd, ∀ l : Fin 4, (sw (wotsLeafAt l g.pos)).isSome
  toDigest : ∀ w, (sw w).isSome → ∃ g ∈ sd, w = wotsLeafAt w.l g.pos
  valid : ∀ w ds, sw w = some ds → WotsOK w.l.val ds
end ShrincsGolfCandidate.S2795.Red
