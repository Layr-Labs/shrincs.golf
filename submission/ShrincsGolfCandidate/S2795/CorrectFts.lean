import ShrincsGolfCandidate.S2795.CorrectHt

/-!
# Correctness: few-time verifier (`CorrectFts.lean`)

From the circuit's guard value, edges and siblings, `ftsVerifyM` computes the circuit's top pair.
-/

namespace ShrincsGolfCandidate.S2795.Correct

open ShrincsGolf OracleComp ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Red

section
variable {h : Hash} {v : CircuitVals} (ha : SiteAgrees h v)
include ha

/-- Levels `d` to 0 of one owner. -/
theorem eval_ftsVerifyClimbM (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (ds : List Nat) (eds : Nat → Node)
    (hds : ∀ d, ds.getD d 0 ≤ cap r.val d) : ∀ d (hd : d < roundL r.val) idx, idx < 2 ^ (d + 1) →
      (∀ j (hj : j ≤ d), eds j = edgeVal v pos r ow ⟨j, by omega⟩ (idx / 2 ^ (d - j) ^^^ 1) (cap r.val j - ds.getD j 0)) →
      evalWithAnswerFn h (ftsVerifyClimbM pos.val r.val ow.val ds eds (d + 1) idx (edgeVal v pos r ow ⟨d, hd⟩ idx 0)) = ownerTop v pos r.val ow.val := by
  intro d
  induction d with
  | zero =>
    intro hd idx hi he
    have hx : idx ^^^ 1 < 2 ^ (0 + 1) := xor_one_lt (n := 1) hi
    have e0 := he 0 le_rfl
    simp only [Nat.sub_zero, pow_zero, Nat.div_one] at e0
    have c1 := eval_edgeChain ha pos r ow ⟨0, hd⟩ idx hi (cap r.val 0) 0 (by simp)
    have c2 := eval_edgeChain ha pos r ow ⟨0, hd⟩ (idx ^^^ 1) hx (ds.getD 0 0) (cap r.val 0 - ds.getD 0 0) (by have := hds 0; dsimp only; omega)
    rw [Nat.sub_add_cancel (hds 0)] at c2
    rw [Nat.zero_add] at c1
    dsimp only at c1 c2
    have hq : idx / 2 = 0 := by omega
    have e1 := edgeVal_end v pos r ow ⟨0, hd⟩ ⟨0, Nat.two_pos⟩
    have e2 := edgeVal_end v pos r ow ⟨0, hd⟩ ⟨1, Nat.one_lt_two⟩
    dsimp only at e1 e2
    rw [ftsVerifyClimbM]
    dsimp only
    rw [evalWithAnswerFn_bind, c1, e0, evalWithAnswerFn_bind, c2, order_nodes (fun i => edgeVal v pos r ow ⟨0, hd⟩ i (cap r.val 0)), hq]
    by_cases h0 : r.val = 0
    · rw [if_neg (by omega), evalWithAnswerFn_bind]
      obtain rfl : r = 0 := Fin.ext h0
      have e := eval_ftsNodeM ha pos 0 ow ⟨0, hd⟩ ⟨0, Nat.one_pos⟩ (.inl rfl)
      have hov : ownerVal v pos 0 ow.val = labelNode v (.inr (ownerRoot pos ow)) := by
        unfold ownerVal; rw [dif_pos ⟨Nat.zero_le _, ow.isLt⟩]; rfl
      have ht : ownerTop v pos (0 : Fin 15).val ow.val = (ownerVal v pos 0 ow.val, 0) := by
        have e : ownerTops v pos 0 ow = [ownerVal v pos 0 ow.val] := if_pos rfl
        unfold ownerTop; rw [dif_pos ⟨(0 : Fin 15).isLt, ow.isLt⟩]
        exact congrArg (fun L : List Node => (L.getD 0 0, L.getD 1 0)) e
      dsimp only at e ⊢
      rw [e, ht, hov]; rfl
    · rw [if_pos ⟨h0, rfl⟩, ownerTop_eq pos r ow h0]
      exact Prod.ext e1 e2
  | succ d ih =>
    intro hd idx hi he
    have h2 : 2 ^ (d + 1 + 1) = 2 * 2 ^ (d + 1) := pow_succ' _ _
    have hx : idx ^^^ 1 < 2 ^ (d + 1 + 1) := by rw [h2] at hi ⊢; exact xor_one_lt hi
    have hq : idx / 2 < 2 ^ (d + 1) := by omega
    have e0 := he (d + 1) le_rfl
    simp only [Nat.sub_self, pow_zero, Nat.div_one] at e0
    have c1 := eval_edgeChain ha pos r ow ⟨d + 1, hd⟩ idx hi (cap r.val (d + 1)) 0 (by simp)
    have c2 := eval_edgeChain ha pos r ow ⟨d + 1, hd⟩ (idx ^^^ 1) hx (ds.getD (d + 1) 0) (cap r.val (d + 1) - ds.getD (d + 1) 0)
      (by have := hds (d + 1); dsimp only; omega)
    rw [Nat.sub_add_cancel (hds _)] at c2
    rw [Nat.zero_add] at c1
    dsimp only at c1 c2
    have e := (eval_ftsNodeM ha pos r ow ⟨d + 1, hd⟩ ⟨idx / 2, hq⟩ (.inr (Nat.succ_ne_zero _))).trans (edgeVal_node pos r ow d hd ⟨idx / 2, hq⟩).symm
    dsimp only at e
    rw [ftsVerifyClimbM]
    dsimp only
    rw [evalWithAnswerFn_bind, c1, e0, evalWithAnswerFn_bind, c2, order_nodes (fun i => edgeVal v pos r ow ⟨d + 1, hd⟩ i (cap r.val (d + 1))),
      if_neg (by omega), evalWithAnswerFn_bind, e]
    refine ih (by omega) _ hq fun j hj => ?_
    rw [he j (by omega), Nat.div_div_eq_div_mul, ← pow_succ', show d - j + 1 = d + 1 - j by omega]

/-- What the few-time verifier needs: the circuit's guard value, edges and siblings. -/
structure FtsOk (v : CircuitVals) (gd : GoodDigest) (sg : ParsedSig) : Prop where
  guard : sg.guard = guardVal v (posFin gd.pos) (gd.owner 14) (gd.ch.leaf 14) (19 - (gd.ch.digits 14).getD 2 0)
  edge : ∀ r < 15, ∀ d < roundL r, sg.chainLike (1 + ftsEdgeOff r + d) = edgeOut v (posFin gd.pos) r (gd.owner r) (gd.ch.leaf r) (gd.ch.digits r) d
  sib : ∀ j < gd.pos.uLog, sg.node j = ownerVal v (posFin gd.pos) j (gd.owner 0 / 2 ^ j ^^^ 1)

/-- Leaf node of round `r`, from the guard (last round) or the top pair `t` of the next round. -/
def verLeafM (gd : GoodDigest) (sg : ParsedSig) (r : Nat) (t : Node × Node) : OracleComp HashSpec Node :=
  if r = 14 then ftsChainM gd.pos.nat 14 (gd.owner 14) 2 (gd.ch.leaf r) (cap 14 2 - (gd.ch.digits r).getD 2 0) ((gd.ch.digits r).getD 2 0) sg.guard
  else hQuery (wireBgsMerge gd.pos.nat r (gd.owner r) (gd.ch.leaf r) t.1 t.2) >>= fun ans => pure (chainNodeOf ans)

theorem eval_guardLeaf (pos : PosN) (o x e : Nat) (ho : o < nOwners (posU pos.val) 14) (he : e ≤ 19) (hx : x < 4) :
    evalWithAnswerFn h (ftsChainM pos.val 14 o 2 x (19 - e) e (guardVal v pos o x (19 - e))) = edgeVal v pos 14 ⟨o, ho⟩ ⟨1, by decide⟩ x 0 := by
  have ho' : o < 512 := ho
  have c := eval_guardChain ha pos o x ho' hx e (19 - e) (by omega)
  rw [Nat.sub_add_cancel he] at c
  rw [c]
  unfold edgeVal guardVal; rw [dif_pos ⟨ho', hx, le_rfl⟩, dif_pos ⟨hx, Nat.zero_le _⟩]
  unfold edgeLabel; rw [dif_pos (by decide), dif_pos (by decide)]; rfl

theorem eval_mergeLeaf (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (x : Nat) (hx : x < 2 ^ roundL r.val) (hr : r.val < 14) :
    evalWithAnswerFn h (hQuery (wireBgsMerge pos.val r.val ow.val x (ownerTop v pos (r.val + 1) (child r.val ow.val x)).1
      (ownerTop v pos (r.val + 1) (child r.val ow.val x)).2) >>= fun ans => pure (chainNodeOf ans)) =
      edgeVal v pos r ow ⟨roundL r.val - 1, Nat.sub_lt (roundL_pos _) Nat.one_pos⟩ x 0 := by
  have hL := roundL_pos r.val
  have hc := child_lt ow.isLt hx
  have et := ownerTop_eq (v := v) pos ⟨r.val + 1, by omega⟩ ⟨child r.val ow.val x, hc⟩ (Nat.succ_ne_zero _)
  dsimp only at et
  have e1 := ha.single (s := .bgsMerge pos ⟨r.val, hr⟩ ow ⟨x, hx⟩) rfl
  rw [et, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  refine (congrArg chainNodeOf e1).trans ?_
  unfold edgeVal; rw [dif_pos ⟨by change x < 2 ^ (roundL r.val - 1 + 1); rwa [Nat.sub_add_cancel hL], Nat.zero_le _⟩]
  unfold edgeLabel; rw [dif_pos (Nat.sub_add_cancel hL), dif_neg (by omega)]; rfl

theorem eval_ftsVerifyRoundsM (gd : GoodDigest) (sg : ParsedSig) (ok : FtsOk v gd sg) : ∀ n ≤ 15, ∀ t,
    (n < 15 → t = ownerTop v (posFin gd.pos) n (gd.owner n)) → 0 < n →
    evalWithAnswerFn h (ftsVerifyRoundsM gd sg n t) = ownerTop v (posFin gd.pos) 0 (gd.owner 0) := by
  have hU : posU (posFin gd.pos).val = gd.pos.U := posU_nat gd.pos
  have how : ∀ r < 15, gd.owner r < nOwners (posU (posFin gd.pos).val) r := fun r hr => by
    rw [hU]; exact owner_lt_nOwners (Nat.two_pow_pos _) gd.ch r hr
  intro n
  induction n with
  | zero => intro _ _ _ h0; exact absurd h0 (lt_irrefl 0)
  | succ r ih =>
    intro hn t ht _
    have hr : r < 15 := hn
    have hL := roundL_pos r
    have hlf := choice_leaf_lt gd.ch hr
    have hlf' : gd.ch.leaf r < 2 ^ (roundL r - 1 + 1) := by rwa [Nat.sub_add_cancel hL]
    have hleaf : evalWithAnswerFn h (verLeafM gd sg r t) =
        edgeVal v (posFin gd.pos) ⟨r, hr⟩ ⟨gd.owner r, how r hr⟩ ⟨roundL r - 1, Nat.sub_lt hL Nat.one_pos⟩ (gd.ch.leaf r) 0 := by
      by_cases h14 : r = 14
      · subst h14
        have he : (gd.ch.digits 14).getD 2 0 ≤ 19 := le_of_le_of_eq (digit_le gd.ch hr 2) cap_guard
        unfold verLeafM
        rw [if_pos rfl, cap_guard, ok.guard]
        exact eval_guardLeaf ha (posFin gd.pos) _ _ _ (how 14 hr) he hlf
      · have eo : gd.owner (r + 1) = child r (gd.owner r) (gd.ch.leaf r) := by
          unfold GoodDigest.owner Choice.leaf; rw [owner, dif_pos hr, dif_pos hr]
        unfold verLeafM
        rw [if_neg h14, ht (by omega), eo]
        exact eval_mergeLeaf ha (posFin gd.pos) ⟨r, hr⟩ ⟨gd.owner r, how r hr⟩ _ hlf (by dsimp only; omega)
    have hcl := eval_ftsVerifyClimbM ha (posFin gd.pos) ⟨r, hr⟩ ⟨gd.owner r, how r hr⟩ (gd.ch.digits r) (fun d => sg.chainLike (1 + ftsEdgeOff r + d))
      (digit_le gd.ch hr) (roundL r - 1) (Nat.sub_lt hL Nat.one_pos) (gd.ch.leaf r) hlf' (fun j hj => by
        have hj' : j < roundL r := by omega
        rw [ok.edge r hr j hj']; unfold edgeOut; rw [dif_pos ⟨hr, how r hr, hj'⟩])
    rw [Nat.sub_add_cancel hL] at hcl
    have hs : ftsVerifyRoundsM gd sg (r + 1) t = verLeafM gd sg r t >>= fun nd =>
        ftsVerifyClimbM (posFin gd.pos).val r (gd.owner r) (gd.ch.digits r) (fun d => sg.chainLike (1 + ftsEdgeOff r + d)) (roundL r) (gd.ch.leaf r) nd >>=
        fun t' => ftsVerifyRoundsM gd sg r t' := by
      rw [ftsVerifyRoundsM, verLeafM]; dsimp only; split_ifs <;> rfl
    rw [hs, evalWithAnswerFn_bind, hleaf, evalWithAnswerFn_bind]
    refine (congrArg (fun t => evalWithAnswerFn h (ftsVerifyRoundsM gd sg r t)) hcl).trans ?_
    rcases Nat.eq_zero_or_pos r with rfl | h0
    · dsimp only; rw [ftsVerifyRoundsM, evalWithAnswerFn_pure]
    · exact ih (by omega) _ (fun _ => rfl) h0

theorem eval_ftsVerifyTreeM (pos : PosN) (sib : Nat → Node) : ∀ n k idx, k + n ≤ posULog pos.val - 1 → idx < 2 ^ (posULog pos.val - k) →
    (∀ j < n, sib (k + j) = ownerVal v pos (k + j) (idx / 2 ^ j ^^^ 1)) →
    evalWithAnswerFn h (ftsVerifyTreeM pos.val sib n k idx (ownerVal v pos k idx)) = ownerVal v pos (k + n) (idx / 2 ^ n)
  | 0, k, idx, _, _, _ => by simp [ftsVerifyTreeM]
  | n + 1, k, idx, hk, hi, hs => by
    have h2 : 2 ^ (posULog pos.val - k) = 2 * 2 ^ (posULog pos.val - (k + 1)) := by rw [← pow_succ']; congr 1; omega
    have hq : idx / 2 < 2 ^ (posULog pos.val - (k + 1)) := by omega
    have hp' : idx / 2 < 2 ^ (posULog pos.val - 1 - k) := lt_of_lt_of_eq hq (by congr 1; omega)
    have e : h (wireBgsMerkle pos.val k (idx / 2) (ownerVal v pos k (2 * (idx / 2))) (ownerVal v pos k (2 * (idx / 2) + 1))) =
        v.av (.bgsMerkle pos ⟨k, by omega⟩ ⟨idx / 2, hp'⟩) := by
      unfold ownerVal; rw [dif_pos ⟨by omega, by omega⟩, dif_pos ⟨by omega, by omega⟩]
      exact ha.single (s := .bgsMerkle pos ⟨k, by omega⟩ ⟨idx / 2, hp'⟩) rfl
    have e' : merkleNodeOf 0 (v.av (.bgsMerkle pos ⟨k, by omega⟩ ⟨idx / 2, hp'⟩)) = ownerVal v pos (k + 1) (idx / 2) := by
      unfold ownerVal; rw [dif_pos ⟨by omega, hq⟩]; rfl
    have h0 := hs 0 (by omega)
    rw [pow_zero, Nat.div_one, Nat.add_zero] at h0
    rw [ftsVerifyTreeM, h0, order_nodes (ownerVal v pos k) idx]
    dsimp only
    rw [ftsMerkleM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, e, evalWithAnswerFn_pure, e',
      eval_ftsVerifyTreeM pos sib n (k + 1) (idx / 2) (by omega) hq (fun j hj => by
        have := hs (j + 1) (by omega)
        rwa [Nat.div_div_eq_div_mul, ← pow_succ', show k + 1 + j = k + (j + 1) by omega]),
      Nat.div_div_eq_div_mul, ← pow_succ', show k + 1 + n = k + (n + 1) by omega]

/-- **The few-time verifier ends in the signed pair.** -/
theorem eval_ftsVerifyM (gd : GoodDigest) (sg : ParsedSig) (ok : FtsOk v gd sg) : evalWithAnswerFn h (ftsVerifyM gd sg) =
    (ownerVal v (posFin gd.pos) (gd.pos.uLog - 1) 0, ownerVal v (posFin gd.pos) (gd.pos.uLog - 1) 1) := by
  have hL : posULog (posFin gd.pos).val = gd.pos.uLog := posULog_nat gd.pos
  have h4 := posULog_ge (posFin gd.pos).val
  have how : gd.owner 0 < 2 ^ gd.pos.uLog := owner_lt_nOwners (Nat.two_pow_pos _) gd.ch 0 (by decide)
  have hs : ftsVerifyM gd sg = ftsVerifyRoundsM gd sg 15 0 >>= fun t =>
    ftsVerifyTreeM (posFin gd.pos).val sg.node (gd.pos.uLog - 1) 0 (gd.owner 0) t.1 >>= fun nd =>
      pure (order (gd.owner 0 / 2 ^ (gd.pos.uLog - 1)) nd (sg.node (gd.pos.uLog - 1))) := rfl
  have ht := eval_ftsVerifyTreeM ha (posFin gd.pos) sg.node (gd.pos.uLog - 1) 0 (gd.owner 0) (by omega) (by rw [hL]; exact how)
    (fun j hj => by rw [Nat.zero_add]; exact ok.sib j (by omega))
  rw [Nat.zero_add] at ht
  have hq : gd.owner 0 / 2 ^ (gd.pos.uLog - 1) / 2 = 0 := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ, Nat.sub_add_cancel (by omega)]; exact Nat.div_eq_of_lt how
  rw [hs, evalWithAnswerFn_bind, eval_ftsVerifyRoundsM ha gd sg ok 15 le_rfl 0 (fun h => absurd h (lt_irrefl _)) (by decide),
    ownerTop_zero _ (by unfold posU; rw [hL]; exact how), evalWithAnswerFn_bind, ht, evalWithAnswerFn_pure, ok.sib _ (by omega),
    order_nodes (ownerVal v (posFin gd.pos) (gd.pos.uLog - 1)), hq]

end

end ShrincsGolfCandidate.S2795.Correct
