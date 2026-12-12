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
    have e : t.vals = t'.vals := PkACD.vals_dep fun j hj => h j (lt_of_lt_of_le hj (by change 3000 ≤ 3000 + x.rk * TIMES + i.val; omega))
    have e2 : (callsOf t'.vals (t.sr x) x)[i.val]? = (callsOf t'.vals (t'.sr x) x)[i.val]? := callsOf_dep fun j hj => by
      have hj' : j < TIMES := hj.trans i.isLt
      rw [PkACD.stream_val _ hj', PkACD.stream_val _ hj']
      exact h (.srch x ⟨j, hj'⟩) (by change 3000 + x.rk * TIMES + j < 3000 + x.rk * TIMES + i.val; omega)
    dsimp only [keyEnc]
    rw [e, e2]
    rcases hu : x.up with _ | w
    · rfl
    · cases (callsOf t'.vals (t'.sr x) x)[i.val]? with
      | none => rfl
      | some q =>
        have hc : auth0CarryOf t.sr w = auth0CarryOf t'.sr w :=
          PkACD.carry_dep h w (by rw [up_some hu]; change 3000 + x.rk * TIMES ≤ 3000 + x.rk * TIMES + i.val; omega)
        unfold Unsent4.encU; dsimp only; rw [hc]
  | wots w c =>
    have hr := PkACD.stree_rk_le w.sub
    exact congrArg (shiftAns w.l) (PkACD.carry_dep h w (by
      change 3000 + w.sub.rk * TIMES ≤ 3001 + 5 * TIMES + c.val
      have : w.sub.rk * TIMES ≤ 5 * TIMES := Nat.mul_le_mul_right TIMES (by omega)
      omega))
  | _ => rfl
theorem keyLoc_inj (sk : SecretKey) (t : HTab) (k k' : HKey) (q : Query) (h : keyLoc sk t k = some q) (h' : keyLoc sk t k' = some q) : k = k' :=
  PkACD.keyLoc_inj facts sk t k k' q h h'

end ShrincsGolfCandidate.S2769.Red.PkLink
