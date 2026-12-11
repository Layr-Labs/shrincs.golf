import ShrincsGolfCandidate.Match.RedBillDet2
import ShrincsGolfCandidate.Match.RedPkB4
import ShrincsGolfCandidate.Match.RedPkC2

/-!
# Packages B and C together: the plan (`PkLink.lean`)

The three open statements of `PlantOver.lean` that `plan` needs. They are in a file of their own, because `PkLink2.lean` uses `planted`, which needs them.
-/

namespace ShrincsGolfCandidate.S2769.Red.PkLink

open ShrincsGolf ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Red

/-- Package B, in the form that packages C and D take. -/
theorem facts : PkACD.SearchFacts where
  dep := PkB.runS_dep
  eval := PkB.eval_runS
  ctx := PkB.search_ctx
  len v f t := (PkB.search_len (ctxOf v t) t.shape t.height (stream f)).trans (PkB.hard_lt t).le
  once := PkB.search_once

theorem keyLoc_dep (sk : SecretKey) (t t' : HTab) (k : HKey) (h : ∀ j, keyRk j < keyRk k → t j = t' j) : keyLoc sk t k = keyLoc sk t' k :=
  PkACD.keyLoc_dep h facts sk
theorem keyEnc_dep (t t' : HTab) (k : HKey) (h : ∀ j, keyRk j < keyRk k → t j = t' j) : keyEnc t k = keyEnc t' k := by
  cases k with
  | srch x i =>
    have e : t.vals = t'.vals := PkACD.vals_dep fun j hj => h j (lt_of_lt_of_le hj (Nat.le_add_right _ _))
    have e2 : (callsOf t'.vals (t.sr x) x)[i.val]? = (callsOf t'.vals (t'.sr x) x)[i.val]? := callsOf_dep fun j hj => by
      have hj' : j < TIMES := hj.trans i.isLt
      rw [PkACD.stream_val _ hj', PkACD.stream_val _ hj']
      exact h (.srch x ⟨j, hj'⟩) (Nat.add_lt_add_left hj 3000)
    dsimp only [keyEnc]
    rw [e, e2]
  | wots w c => exact congrArg (shiftAns w.l) (PkACD.carry_dep h w (by change 3000 ≤ 3001 + TIMES + c.val; omega))
  | _ => rfl
theorem keyLoc_inj (sk : SecretKey) (t : HTab) (k k' : HKey) (q : Query) (h : keyLoc sk t k = some q) (h' : keyLoc sk t k' = some q) : k = k' :=
  PkACD.keyLoc_inj facts sk t k k' q h h'

end ShrincsGolfCandidate.S2769.Red.PkLink
