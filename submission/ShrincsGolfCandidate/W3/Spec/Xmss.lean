import ShrincsGolfCandidate.W3.Spec.WotsC

/-!
# Wave 3 (ported from Wave 2) XMSS Merkle Tree and Auth-Path Climb

* `xmssTree`: left-to-right post-order Merkle tree builder of height `h` (`8` or `9`), producing
  `(root, authPath, harvestedWotsSig)` with the exact same query sequence as stack-based `treehash`.
* `xmssTree_root_indep`: the query trace and root of `xmssTree` are independent of `targetLeaf`
  and `targetDigits` (so `keygen` and `sign` layer 4 execute the exact same oracle trace!).
* `xmssClimb` + `xmssClimb_honest`: bottom-to-top root recovery matching `xmssTree`.
-/

namespace ShrincsGolfCandidate.W3.Spec
open ShrincsGolf OracleComp

/-- Left-to-right post-order XMSS tree of height `h` starting at leaf `startIdx`
(assumed a multiple of `2 ^ h`). -/
def xmssTree (layer : Fin 5) (treeIdx : Nat) (sk : SecretKey)
    (targetLeaf : Nat) (targetDigits : Option (Fin 20 → BitVec 6)) :
    (h : Nat) → (startIdx : Nat) →
    OracleComp HashSpec (Bytes 16 × (Fin h → Bytes 16) × Option (Fin 20 → Bytes 16))
  | 0, idx => do
      let hd := if idx == targetLeaf then targetDigits else none
      let (pk, sigOpt) ← wotsLeafGen layer treeIdx idx sk hd
      pure (pk, Fin.elim0, sigOpt)
  | h + 1, startIdx => do
      let (leftRoot, leftAuth, leftSig) ←
        xmssTree layer treeIdx sk targetLeaf targetDigits h startIdx
      let (rightRoot, rightAuth, rightSig) ←
        xmssTree layer treeIdx sk targetLeaf targetDigits h (startIdx + 2 ^ h)
      let parent ← hashXmssNode layer treeIdx (h + 1) (startIdx / 2 ^ (h + 1)) leftRoot rightRoot
      let inLeft := targetLeaf < startIdx + 2 ^ h
      let auth : Fin (h + 1) → Bytes 16 := fun j =>
        if hj : j.val < h then
          (if inLeft then leftAuth else rightAuth) ⟨j.val, hj⟩
        else
          if inLeft then rightRoot else leftRoot
      let sigOpt := if inLeft then leftSig else rightSig
      pure (parent, auth, sigOpt)

/-- Pure root-only XMSS tree (no target/harvesting), for trace-invariance proofs. -/
def xmssTreeRoot (layer : Fin 5) (treeIdx : Nat) (sk : SecretKey) :
    (h : Nat) → (startIdx : Nat) → OracleComp HashSpec (Bytes 16)
  | 0, idx => Prod.fst <$> wotsLeafGen layer treeIdx idx sk none
  | h + 1, startIdx => do
      let leftRoot ← xmssTreeRoot layer treeIdx sk h startIdx
      let rightRoot ← xmssTreeRoot layer treeIdx sk h (startIdx + 2 ^ h)
      hashXmssNode layer treeIdx (h + 1) (startIdx / 2 ^ (h + 1)) leftRoot rightRoot

private theorem bind_map_fst' {α β γ : Type} (c : OracleComp HashSpec (α × β))
    (f : α → OracleComp HashSpec γ) :
    (c >>= fun p => f p.1) = (Prod.fst <$> c) >>= f := by
  rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_def, pure_bind]

theorem xmssTree_fst_eq_root (layer : Fin 5) (treeIdx : Nat) (sk : SecretKey)
    (targetLeaf : Nat) (targetDigits : Option (Fin 20 → BitVec 6)) (h : Nat) :
    ∀ (startIdx : Nat),
      Prod.fst <$> xmssTree layer treeIdx sk targetLeaf targetDigits h startIdx =
        xmssTreeRoot layer treeIdx sk h startIdx := by
  induction h with
  | zero =>
      intro idx
      simp only [xmssTree, xmssTreeRoot, map_bind, map_pure]
      have h := wotsLeafGen_fst_indep layer treeIdx idx sk
        (if idx == targetLeaf then targetDigits else none) none
      simpa [map_eq_bind_pure_comp] using h
  | succ h ih =>
      intro startIdx
      simp only [xmssTree, xmssTreeRoot, map_bind, map_pure, bind_pure]
      calc _ = (xmssTree layer treeIdx sk targetLeaf targetDigits h startIdx >>= fun l =>
            xmssTreeRoot layer treeIdx sk h (startIdx + 2 ^ h) >>= fun r =>
              hashXmssNode layer treeIdx (h + 1) (startIdx / 2 ^ (h + 1)) l.1 r) := by
            refine bind_congr fun l => ?_
            rw [bind_map_fst' _ (fun r => hashXmssNode layer treeIdx (h + 1) (startIdx / 2 ^ (h + 1)) l.1 r),
              ih (startIdx + 2 ^ h)]
        _ = (Prod.fst <$> xmssTree layer treeIdx sk targetLeaf targetDigits h startIdx) >>= fun l =>
            xmssTreeRoot layer treeIdx sk h (startIdx + 2 ^ h) >>= fun r =>
              hashXmssNode layer treeIdx (h + 1) (startIdx / 2 ^ (h + 1)) l r :=
            bind_map_fst' _ (fun l => xmssTreeRoot layer treeIdx sk h (startIdx + 2 ^ h) >>= fun r =>
              hashXmssNode layer treeIdx (h + 1) (startIdx / 2 ^ (h + 1)) l r)
        _ = _ := by rw [ih startIdx]

/-- The root computation and exact oracle trace of `xmssTree` do not depend on `targetLeaf` or
`targetDigits`. -/
theorem xmssTree_root_indep (layer : Fin 5) (treeIdx : Nat) (sk : SecretKey)
    (t₁ t₂ : Nat) (d₁ d₂ : Option (Fin 20 → BitVec 6)) (h startIdx : Nat) :
    Prod.fst <$> xmssTree layer treeIdx sk t₁ d₁ h startIdx =
      Prod.fst <$> xmssTree layer treeIdx sk t₂ d₂ h startIdx := by
  rw [xmssTree_fst_eq_root, xmssTree_fst_eq_root]

/-- Bottom-to-top auth-path climb starting at `height` and node index `idx`. -/
def xmssClimbAux (layer : Fin 5) (treeIdx : Nat) :
    (rem : Nat) → (height idx : Nat) → Bytes 16 → (Fin rem → Bytes 16) →
    OracleComp HashSpec (Bytes 16)
  | 0, _, _, node, _ => pure node
  | rem + 1, height, idx, node, auth => do
      let sib := auth ⟨0, Nat.succ_pos rem⟩
      let parent ←
        if idx % 2 == 0 then
          hashXmssNode layer treeIdx height (idx / 2) node sib
        else
          hashXmssNode layer treeIdx height (idx / 2) sib node
      xmssClimbAux layer treeIdx rem (height + 1) (idx / 2) parent (fun j => auth j.succ)

def xmssClimb (layer : Fin 5) (treeIdx h leafIdx : Nat) (leaf : Bytes 16)
    (auth : Fin h → Bytes 16) : OracleComp HashSpec (Bytes 16) :=
  xmssClimbAux layer treeIdx h 1 leafIdx leaf auth

theorem xmssClimbAux_snoc (layer : Fin 5) (treeIdx : Nat) (h : Nat) :
    ∀ (height idx : Nat) (leaf : Bytes 16) (auth : Fin (h + 1) → Bytes 16),
      xmssClimbAux layer treeIdx (h + 1) height idx leaf auth =
        (xmssClimbAux layer treeIdx h height idx leaf (fun j => auth j.castSucc) >>= fun sub =>
          if (idx / 2 ^ h) % 2 == 0 then
            hashXmssNode layer treeIdx (height + h) (idx / 2 ^ h / 2) sub (auth ⟨h, Nat.lt_succ_self h⟩)
          else
            hashXmssNode layer treeIdx (height + h) (idx / 2 ^ h / 2) (auth ⟨h, Nat.lt_succ_self h⟩) sub) := by
  induction h with
  | zero =>
      intro height idx leaf auth
      simp only [xmssClimbAux, Nat.pow_zero, Nat.div_one, Nat.add_zero, pure_bind, bind_pure]
  | succ h ih =>
      intro height idx leaf auth
      conv_lhs => rw [xmssClimbAux]
      conv_rhs => arg 1; rw [xmssClimbAux]
      have h1 : height + 1 + h = height + (h + 1) := by omega
      have h2 : idx / 2 / 2 ^ h = idx / 2 ^ (h + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      by_cases hbit : (idx % 2 == 0) = true
      · simp only [hbit, ite_true, bind_assoc]
        refine bind_congr fun parent => ?_
        rw [ih (height + 1) (idx / 2) parent (fun j => auth j.succ), h1, h2]
        rfl
      · simp only [if_neg hbit, bind_assoc]
        refine bind_congr fun parent => ?_
        rw [ih (height + 1) (idx / 2) parent (fun j => auth j.succ), h1, h2]
        rfl

/-- **XMSS functional completeness:** for any fixed oracle `H`, aligned subtree start `k * 2^h`,
and `targetLeaf ∈ [k * 2^h, (k+1) * 2^h)`, `xmssTree` harvests the leaf signature for
`targetLeaf` and `xmssClimb` from that leaf's public key recovers the exact tree root. -/
theorem xmssClimb_honest (H : Hash) (layer : Fin 5) (treeIdx : Nat) (sk : SecretKey)
    (targetLeaf : Nat) (digs : Fin 20 → BitVec 6) (h : Nat) :
    ∀ (k : Nat),
      k * 2 ^ h ≤ targetLeaf → targetLeaf < k * 2 ^ h + 2 ^ h →
      let treeRes := evalWithAnswerFn H (xmssTree layer treeIdx sk targetLeaf (some digs) h (k * 2 ^ h))
      let leafRes := evalWithAnswerFn H (wotsLeafGen layer treeIdx targetLeaf sk (some digs))
      treeRes.2.2 = leafRes.2 ∧
      evalWithAnswerFn H (xmssClimb layer treeIdx h targetLeaf leafRes.1 treeRes.2.1) = treeRes.1 := by
  induction h with
  | zero =>
      intro k hge hlt
      have heq : k = targetLeaf := by simp at hge hlt; omega
      subst heq
      simp only [Nat.pow_zero, Nat.mul_one, xmssTree, beq_self_eq_true, ite_true,
        evalWithAnswerFn_bind, evalWithAnswerFn_pure, xmssClimb, xmssClimbAux, and_self]
  | succ h ih =>
      intro k hge hlt
      dsimp only
      have hpow : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [Nat.pow_succ]; omega
      have hkL : k * 2 ^ (h + 1) = (2 * k) * 2 ^ h := by rw [Nat.pow_succ]; ring
      have hkR : k * 2 ^ (h + 1) + 2 ^ h = (2 * k + 1) * 2 ^ h := by rw [Nat.pow_succ]; ring
      have hkR2 : (2 * k + 1) * 2 ^ h + 2 ^ h = k * 2 ^ (h + 1) + 2 ^ (h + 1) := by
        rw [Nat.pow_succ]; ring
      simp only [xmssTree, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      set L := evalWithAnswerFn H (xmssTree layer treeIdx sk targetLeaf (some digs) h (k * 2 ^ (h + 1)))
      set R := evalWithAnswerFn H (xmssTree layer treeIdx sk targetLeaf (some digs) h (k * 2 ^ (h + 1) + 2 ^ h))
      set leafRes := evalWithAnswerFn H (wotsLeafGen layer treeIdx targetLeaf sk (some digs))
      have hdiv_top : k * 2 ^ (h + 1) / 2 ^ (h + 1) = k :=
        Nat.mul_div_cancel k (Nat.pos_of_ne_zero (by positivity))
      have hcur_div : targetLeaf / 2 ^ (h + 1) = k := by
        apply Nat.div_eq_of_lt_le
        · exact hge
        · rw [Nat.succ_mul]; omega
      have hq2 : targetLeaf / 2 ^ h / 2 = k := by
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]; exact hcur_div
      rw [xmssClimb, xmssClimbAux_snoc, evalWithAnswerFn_bind]
      by_cases hLeft : targetLeaf < k * 2 ^ (h + 1) + 2 ^ h
      · have ihL := ih (2 * k) (by omega) (by omega)
        simp only [← hkL] at ihL
        have hbit : (targetLeaf / 2 ^ h) % 2 = 0 := by
          have hq : targetLeaf / 2 ^ h = 2 * k := by
            apply Nat.div_eq_of_lt_le
            · omega
            · rw [Nat.succ_mul]; omega
          rw [hq]; omega
        have hauth_sub : (fun j : Fin h =>
            if hj : j.castSucc.val < h then
              (if targetLeaf < k * 2 ^ (h + 1) + 2 ^ h then L.2.1 else R.2.1) ⟨j.castSucc.val, hj⟩
            else if targetLeaf < k * 2 ^ (h + 1) + 2 ^ h then R.1 else L.1) = L.2.1 := by
          funext j; simp [j.isLt, hLeft]
        have htop : (if hj : (⟨h, Nat.lt_succ_self h⟩ : Fin (h + 1)).val < h then
            (if targetLeaf < k * 2 ^ (h + 1) + 2 ^ h then L.2.1 else R.2.1) ⟨h, hj⟩
          else if targetLeaf < k * 2 ^ (h + 1) + 2 ^ h then R.1 else L.1) = R.1 := by
          simp [hLeft]
        rw [if_pos hLeft, hauth_sub]
        have ihL2 : evalWithAnswerFn H (xmssClimbAux layer treeIdx h 1 targetLeaf leafRes.1 L.2.1) = L.1 := ihL.2
        rw [ihL2, htop, hbit, hq2, hdiv_top, show 1 + h = h + 1 by omega]
        simp only [beq_self_eq_true, ite_true]
        exact ⟨ihL.1, trivial⟩
      · have ihR := ih (2 * k + 1) (by omega) (by omega)
        simp only [← hkR] at ihR
        have hbit : (targetLeaf / 2 ^ h) % 2 = 1 := by
          have hq : targetLeaf / 2 ^ h = 2 * k + 1 := by
            apply Nat.div_eq_of_lt_le
            · omega
            · rw [Nat.succ_mul]; omega
          rw [hq]; omega
        have hauth_sub : (fun j : Fin h =>
            if hj : j.castSucc.val < h then
              (if targetLeaf < k * 2 ^ (h + 1) + 2 ^ h then L.2.1 else R.2.1) ⟨j.castSucc.val, hj⟩
            else if targetLeaf < k * 2 ^ (h + 1) + 2 ^ h then R.1 else L.1) = R.2.1 := by
          funext j; simp [j.isLt, hLeft]
        have htop : (if hj : (⟨h, Nat.lt_succ_self h⟩ : Fin (h + 1)).val < h then
            (if targetLeaf < k * 2 ^ (h + 1) + 2 ^ h then L.2.1 else R.2.1) ⟨h, hj⟩
          else if targetLeaf < k * 2 ^ (h + 1) + 2 ^ h then R.1 else L.1) = L.1 := by
          simp [hLeft]
        rw [if_neg hLeft, hauth_sub]
        have ihR2 : evalWithAnswerFn H (xmssClimbAux layer treeIdx h 1 targetLeaf leafRes.1 R.2.1) = R.1 := ihR.2
        rw [ihR2, htop, hbit, hq2, hdiv_top, show 1 + h = h + 1 by omega]
        have hne : ((1 : Nat) == 0) = false := rfl
        rw [hne]
        simp only [Bool.false_eq_true, ite_false]
        exact ⟨ihR.1, trivial⟩

/-- Corollary at `startIdx = 0` without unfolding `xmssTree`. -/
theorem xmssClimb_honest_zero (H : Hash) (layer : Fin 5) (treeIdx : Nat) (sk : SecretKey)
    (targetLeaf : Nat) (digs : Fin 20 → BitVec 6) (h : Nat) (hlt : targetLeaf < 2 ^ h) :
    let treeRes := evalWithAnswerFn H (xmssTree layer treeIdx sk targetLeaf (some digs) h 0)
    let leafRes := evalWithAnswerFn H (wotsLeafGen layer treeIdx targetLeaf sk (some digs))
    treeRes.2.2 = leafRes.2 ∧
    evalWithAnswerFn H (xmssClimb layer treeIdx h targetLeaf leafRes.1 treeRes.2.1) = treeRes.1 := by
  have h0 := xmssClimb_honest H layer treeIdx sk targetLeaf digs h 0
    (by simp) (by simpa using hlt)
  rw [Nat.zero_mul] at h0
  exact h0

end ShrincsGolfCandidate.W3.Spec
