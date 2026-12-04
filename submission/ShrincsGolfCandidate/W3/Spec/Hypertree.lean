import ShrincsGolfCandidate.W3.Spec.Xmss

/-!
# Wave 3 (ported from Wave 2) Hypertree (`d = 5`, heights `(9, 9, 9, 8, 8)`, top layer `hp = 8`)

* `LayerSig hp` and concrete 5-layer `HtSig`.
* Symbolic-height `htLayerSign` / `htLayerVerify` with universal compression bound and functional
  completeness (`htLayerVerify_honest`) proved without unfolding concrete `xmssTree` heights.
* `keygenCore`, `htSign`, `htVerify`, universal `eval_htVerify_compressions_le (≤ 3,078)`, and
  full 5-layer functional completeness (`htVerify_honest`).
-/

namespace ShrincsGolfCandidate.W3.Spec
open ShrincsGolf OracleComp

/-! ### Layer signatures and address decomposition -/

/-- One hypertree layer signature: `wotsCtr[3] || wotsSig[320] || xmssAuth[16 * hp]`. -/
structure LayerSig (hp : Nat) where
  wotsCtr : Bytes 3
  wotsSig : Fin 20 → Bytes 16
  xmssAuth : Fin hp → Bytes 16

/-- Concrete 5-layer hypertree signature with bottom-to-top heights `(9, 9, 9, 8, 8)`. -/
structure HtSig where
  l0 : LayerSig 9
  l1 : LayerSig 9
  l2 : LayerSig 9
  l3 : LayerSig 8
  l4 : LayerSig 8

/-- Remaining position bits at layer `l` (`pos >>> layerPosShift l`). -/
def layerPos (pos : BitVec 43) (l : Fin 5) : Nat :=
  pos.toNat / 2 ^ (layerPosShift l)

/-- Leaf index within layer `l`'s XMSS tree (`0 .. 2^(layerHeight l) - 1`). -/
def layerLeafIdx (pos : BitVec 43) (l : Fin 5) : Nat :=
  layerPos pos l % 2 ^ (layerHeight l)

/-- Tree index of layer `l`'s XMSS tree (`0 .. 2^(layerTreeBits l) - 1`). -/
def layerTreeIdx (pos : BitVec 43) (l : Fin 5) : Nat :=
  layerPos pos l / 2 ^ (layerHeight l)

theorem layerLeafIdx_lt (pos : BitVec 43) (l : Fin 5) :
    layerLeafIdx pos l < 2 ^ layerHeight l :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero (by positivity))

theorem layerTreeIdx_lt (pos : BitVec 43) (l : Fin 5) :
    layerTreeIdx pos l < 2 ^ layerTreeBits l := by
  have hpos : pos.toNat < 2 ^ 43 := pos.isLt
  fin_cases l <;>
    simp only [layerTreeIdx, layerPos, layerPosShift, layerHeight, layerTreeBits] <;>
    omega

theorem layerTreeIdx_top (pos : BitVec 43) :
    layerTreeIdx pos (4 : Fin 5) = 0 := by
  have h := layerTreeIdx_lt pos (4 : Fin 5)
  simp only [layerTreeBits, Nat.pow_zero] at h
  omega

/-! ### Symbolic single-layer sign and verify -/

/-- Sign `msgRoot` at hypertree layer `l` of height `hp`: grinds WOTS+C `digestC` first, then
builds the XMSS tree in a single pass harvesting `wotsSig` and `xmssAuth`. -/
def htLayerSign (l : Fin 5) (hp : Nat) (treeIdx leafIdx : Nat) (sk : SecretKey)
    (msgRoot : Bytes 16) : OracleComp HashSpec (Option (Bytes 16 × LayerSig hp) × Nat) := do
  let (digOpt, trials) ← wotsGrind l treeIdx leafIdx msgRoot
  match digOpt with
  | none => pure (none, trials)
  | some (wotsCtr, dig) => do
      let (root, auth, sigOpt) ← xmssTree l treeIdx sk leafIdx (some (wotsDigit dig)) hp 0
      let wotsSig := sigOpt.getD (fun _ => 0#128)
      pure (some (root, ⟨wotsCtr, wotsSig, auth⟩), trials + xmssTreeCompressions hp)

/-- Verify `lsig` against `msgRoot` at hypertree layer `l` of height `hp`: early-rejects in `1`
compression on invalid `digestC`, else costs `559 + hp` compressions. -/
def htLayerVerify (l : Fin 5) (hp : Nat) (treeIdx leafIdx : Nat) (msgRoot : Bytes 16)
    (lsig : LayerSig hp) : OracleComp HashSpec (Option (Bytes 16) × Nat) := do
  let (pkOpt, wcomp) ← wotsVerify l treeIdx leafIdx msgRoot lsig.wotsCtr lsig.wotsSig
  match pkOpt with
  | none => pure (none, wcomp)
  | some pk => do
      let root ← xmssClimb l treeIdx hp leafIdx pk lsig.xmssAuth
      pure (some root, wcomp + hp)

theorem eval_htLayerVerify_compressions_le (H : Hash) (l : Fin 5) (hp : Nat)
    (treeIdx leafIdx : Nat) (msgRoot : Bytes 16) (lsig : LayerSig hp) :
    (evalWithAnswerFn H (htLayerVerify l hp treeIdx leafIdx msgRoot lsig)).2 ≤
      WOTS_VERIFY_COMPRESSIONS + hp := by
  have hw := eval_wotsVerify_compressions_le H l treeIdx leafIdx msgRoot lsig.wotsCtr lsig.wotsSig
  simp only [htLayerVerify, evalWithAnswerFn_bind]
  cases hpk : (evalWithAnswerFn H (wotsVerify l treeIdx leafIdx msgRoot lsig.wotsCtr lsig.wotsSig)).1
  · simp only [evalWithAnswerFn_pure]; omega
  · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]; omega

/-- Symbolic single-layer functional completeness (zero concrete tree unfolding). -/
theorem htLayerVerify_honest (H : Hash) (l : Fin 5) (hp : Nat) (treeIdx leafIdx : Nat)
    (sk : SecretKey) (msgRoot : Bytes 16) (root : Bytes 16) (lsig : LayerSig hp)
    (hleaf : leafIdx < 2 ^ hp)
    (hsign : (evalWithAnswerFn H (htLayerSign l hp treeIdx leafIdx sk msgRoot)).1 =
      some (root, lsig)) :
    root = evalWithAnswerFn H (xmssTreeRoot l treeIdx sk hp 0) ∧
    (evalWithAnswerFn H (htLayerVerify l hp treeIdx leafIdx msgRoot lsig)).1 = some root := by
  simp only [htLayerSign, evalWithAnswerFn_bind] at hsign
  cases hgr : (evalWithAnswerFn H (wotsGrind l treeIdx leafIdx msgRoot)).1 with
  | none => simp [hgr] at hsign
  | some p =>
      rcases p with ⟨wotsCtr, dig⟩
      have ⟨hdig, hgood⟩ := eval_wotsGrindLoop_some H l treeIdx leafIdx msgRoot T_WOTS 0 wotsCtr dig hgr
      simp only [hgr, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Option.some.injEq,
        Prod.mk.injEq] at hsign
      rcases hsign with ⟨rfl, rfl⟩
      have hroot_eq :
          (evalWithAnswerFn H (xmssTree l treeIdx sk leafIdx (some (wotsDigit dig)) hp 0)).1 =
            evalWithAnswerFn H (xmssTreeRoot l treeIdx sk hp 0) := by
        have := congrArg (evalWithAnswerFn H)
          (xmssTree_fst_eq_root l treeIdx sk leafIdx (some (wotsDigit dig)) hp 0)
        simpa [evalWithAnswerFn_map] using this
      have ⟨hsig_eq, hclimb⟩ :=
        xmssClimb_honest_zero H l treeIdx sk leafIdx (wotsDigit dig) hp hleaf
      have ⟨wsig, hwsig, hvw⟩ :=
        wotsVerify_honest H l treeIdx leafIdx sk msgRoot wotsCtr dig hdig hgood
      have hgetD : (evalWithAnswerFn H
          (xmssTree l treeIdx sk leafIdx (some (wotsDigit dig)) hp 0)).2.2.getD (fun _ => 0#128) =
          wsig := by
        rw [hsig_eq, hwsig]; rfl
      refine ⟨hroot_eq, ?_⟩
      simp only [htLayerVerify, evalWithAnswerFn_bind, hgetD, hvw, evalWithAnswerFn_pure,
        Option.some.injEq]
      exact hclimb

/-! ### Top-layer keygen and 5-layer hypertree sign/verify -/

/-- Key generation core (`326,911` compressions): top XMSS tree (`layer = 4, treeIdx = 0, hp = 8`). -/
def keygenCore (sk : SecretKey) : OracleComp HashSpec PublicKey :=
  xmssTreeRoot (4 : Fin 5) 0 sk 8 0

/-- 5-layer hypertree signing (bottom-to-top, heights `9, 9, 9, 8, 8`). -/
def htSign (sk : SecretKey) (pos : BitVec 43) (forsRoot : Bytes 16) :
    OracleComp HashSpec (Option HtSig × Nat) := do
  let (r0, c0) ← htLayerSign (0 : Fin 5) 9 (layerTreeIdx pos (0 : Fin 5))
    (layerLeafIdx pos (0 : Fin 5)) sk forsRoot
  match r0 with
  | none => pure (none, c0)
  | some (root0, s0) => do
      let (r1, c1) ← htLayerSign (1 : Fin 5) 9 (layerTreeIdx pos (1 : Fin 5))
        (layerLeafIdx pos (1 : Fin 5)) sk root0
      match r1 with
      | none => pure (none, c0 + c1)
      | some (root1, s1) => do
          let (r2, c2) ← htLayerSign (2 : Fin 5) 9 (layerTreeIdx pos (2 : Fin 5))
            (layerLeafIdx pos (2 : Fin 5)) sk root1
          match r2 with
          | none => pure (none, c0 + c1 + c2)
          | some (root2, s2) => do
              let (r3, c3) ← htLayerSign (3 : Fin 5) 8 (layerTreeIdx pos (3 : Fin 5))
                (layerLeafIdx pos (3 : Fin 5)) sk root2
              match r3 with
              | none => pure (none, c0 + c1 + c2 + c3)
              | some (root3, s3) => do
                  let (r4, c4) ← htLayerSign (4 : Fin 5) 8 (layerTreeIdx pos (4 : Fin 5))
                    (layerLeafIdx pos (4 : Fin 5)) sk root3
                  match r4 with
                  | none => pure (none, c0 + c1 + c2 + c3 + c4)
                  | some (_, s4) => pure (some ⟨s0, s1, s2, s3, s4⟩, c0 + c1 + c2 + c3 + c4)

/-- 5-layer hypertree verification (bottom-to-top, early reject on any bad `digestC`). -/
def htVerify (pos : BitVec 43) (forsRoot : Bytes 16) (ht : HtSig) :
    OracleComp HashSpec (Option PublicKey × Nat) := do
  let (r0, c0) ← htLayerVerify (0 : Fin 5) 9 (layerTreeIdx pos (0 : Fin 5))
    (layerLeafIdx pos (0 : Fin 5)) forsRoot ht.l0
  match r0 with
  | none => pure (none, c0)
  | some root0 => do
      let (r1, c1) ← htLayerVerify (1 : Fin 5) 9 (layerTreeIdx pos (1 : Fin 5))
        (layerLeafIdx pos (1 : Fin 5)) root0 ht.l1
      match r1 with
      | none => pure (none, c0 + c1)
      | some root1 => do
          let (r2, c2) ← htLayerVerify (2 : Fin 5) 9 (layerTreeIdx pos (2 : Fin 5))
            (layerLeafIdx pos (2 : Fin 5)) root1 ht.l2
          match r2 with
          | none => pure (none, c0 + c1 + c2)
          | some root2 => do
              let (r3, c3) ← htLayerVerify (3 : Fin 5) 8 (layerTreeIdx pos (3 : Fin 5))
                (layerLeafIdx pos (3 : Fin 5)) root2 ht.l3
              match r3 with
              | none => pure (none, c0 + c1 + c2 + c3)
              | some root3 => do
                  let (r4, c4) ← htLayerVerify (4 : Fin 5) 8 (layerTreeIdx pos (4 : Fin 5))
                    (layerLeafIdx pos (4 : Fin 5)) root3 ht.l4
                  match r4 with
                  | none => pure (none, c0 + c1 + c2 + c3 + c4)
                  | some pk => pure (some pk, c0 + c1 + c2 + c3 + c4)

theorem eval_htVerify_compressions_le (H : Hash) (pos : BitVec 43) (forsRoot : Bytes 16)
    (ht : HtSig) :
    (evalWithAnswerFn H (htVerify pos forsRoot ht)).2 ≤ HT_VERIFY_MAX_COMPRESSIONS := by
  have hmax : HT_VERIFY_MAX_COMPRESSIONS =
      (WOTS_VERIFY_COMPRESSIONS + 9) + (WOTS_VERIFY_COMPRESSIONS + 9) +
      (WOTS_VERIFY_COMPRESSIONS + 9) + (WOTS_VERIFY_COMPRESSIONS + 8) +
      (WOTS_VERIFY_COMPRESSIONS + 8) := by decide
  rw [hmax]
  simp only [htVerify, evalWithAnswerFn_bind]
  have h0 := eval_htLayerVerify_compressions_le H (0 : Fin 5) 9
    (layerTreeIdx pos (0 : Fin 5)) (layerLeafIdx pos (0 : Fin 5)) forsRoot ht.l0
  cases (evalWithAnswerFn H (htLayerVerify (0 : Fin 5) 9 (layerTreeIdx pos (0 : Fin 5))
      (layerLeafIdx pos (0 : Fin 5)) forsRoot ht.l0)).1 with
  | none => simp only [evalWithAnswerFn_pure]; omega
  | some root0 =>
      simp only [evalWithAnswerFn_bind]
      have h1 := eval_htLayerVerify_compressions_le H (1 : Fin 5) 9
        (layerTreeIdx pos (1 : Fin 5)) (layerLeafIdx pos (1 : Fin 5)) root0 ht.l1
      cases (evalWithAnswerFn H (htLayerVerify (1 : Fin 5) 9 (layerTreeIdx pos (1 : Fin 5))
          (layerLeafIdx pos (1 : Fin 5)) root0 ht.l1)).1 with
      | none => simp only [evalWithAnswerFn_pure]; omega
      | some root1 =>
          simp only [evalWithAnswerFn_bind]
          have h2 := eval_htLayerVerify_compressions_le H (2 : Fin 5) 9
            (layerTreeIdx pos (2 : Fin 5)) (layerLeafIdx pos (2 : Fin 5)) root1 ht.l2
          cases (evalWithAnswerFn H (htLayerVerify (2 : Fin 5) 9 (layerTreeIdx pos (2 : Fin 5))
              (layerLeafIdx pos (2 : Fin 5)) root1 ht.l2)).1 with
          | none => simp only [evalWithAnswerFn_pure]; omega
          | some root2 =>
              simp only [evalWithAnswerFn_bind]
              have h3 := eval_htLayerVerify_compressions_le H (3 : Fin 5) 8
                (layerTreeIdx pos (3 : Fin 5)) (layerLeafIdx pos (3 : Fin 5)) root2 ht.l3
              cases (evalWithAnswerFn H (htLayerVerify (3 : Fin 5) 8 (layerTreeIdx pos (3 : Fin 5))
                  (layerLeafIdx pos (3 : Fin 5)) root2 ht.l3)).1 with
              | none => simp only [evalWithAnswerFn_pure]; omega
              | some root3 =>
                  simp only [evalWithAnswerFn_bind]
                  have h4 := eval_htLayerVerify_compressions_le H (4 : Fin 5) 8
                    (layerTreeIdx pos (4 : Fin 5)) (layerLeafIdx pos (4 : Fin 5)) root3 ht.l4
                  cases (evalWithAnswerFn H (htLayerVerify (4 : Fin 5) 8 (layerTreeIdx pos (4 : Fin 5))
                      (layerLeafIdx pos (4 : Fin 5)) root3 ht.l4)).1 with
                  | none => simp only [evalWithAnswerFn_pure]; omega
                  | some pk => simp only [evalWithAnswerFn_pure]; omega

/-- **5-layer hypertree functional completeness:** if `htSign` returns `some ht`, then `htVerify`
recovers the exact top-layer public key `keygenCore`. -/
theorem htVerify_honest (H : Hash) (sk : SecretKey) (pos : BitVec 43) (forsRoot : Bytes 16)
    (ht : HtSig)
    (hsign : (evalWithAnswerFn H (htSign sk pos forsRoot)).1 = some ht) :
    (evalWithAnswerFn H (htVerify pos forsRoot ht)).1 =
      some (evalWithAnswerFn H (keygenCore sk)) := by
  simp only [htSign, evalWithAnswerFn_bind] at hsign
  cases h0 : (evalWithAnswerFn H (htLayerSign (0 : Fin 5) 9 (layerTreeIdx pos (0 : Fin 5))
      (layerLeafIdx pos (0 : Fin 5)) sk forsRoot)).1 with
  | none => simp [h0] at hsign
  | some p0 =>
      rcases p0 with ⟨root0, s0⟩
      simp only [h0, evalWithAnswerFn_bind] at hsign
      cases h1 : (evalWithAnswerFn H (htLayerSign (1 : Fin 5) 9 (layerTreeIdx pos (1 : Fin 5))
          (layerLeafIdx pos (1 : Fin 5)) sk root0)).1 with
      | none => simp [h1] at hsign
      | some p1 =>
          rcases p1 with ⟨root1, s1⟩
          simp only [h1, evalWithAnswerFn_bind] at hsign
          cases h2 : (evalWithAnswerFn H (htLayerSign (2 : Fin 5) 9 (layerTreeIdx pos (2 : Fin 5))
              (layerLeafIdx pos (2 : Fin 5)) sk root1)).1 with
          | none => simp [h2] at hsign
          | some p2 =>
              rcases p2 with ⟨root2, s2⟩
              simp only [h2, evalWithAnswerFn_bind] at hsign
              cases h3 : (evalWithAnswerFn H (htLayerSign (3 : Fin 5) 8 (layerTreeIdx pos (3 : Fin 5))
                  (layerLeafIdx pos (3 : Fin 5)) sk root2)).1 with
              | none => simp [h3] at hsign
              | some p3 =>
                  rcases p3 with ⟨root3, s3⟩
                  simp only [h3, evalWithAnswerFn_bind] at hsign
                  cases h4 : (evalWithAnswerFn H (htLayerSign (4 : Fin 5) 8 (layerTreeIdx pos (4 : Fin 5))
                      (layerLeafIdx pos (4 : Fin 5)) sk root3)).1 with
                  | none => simp [h4] at hsign
                  | some p4 =>
                      rcases p4 with ⟨root4, s4⟩
                      simp only [h4, evalWithAnswerFn_pure, Option.some.injEq] at hsign
                      subst hsign
                      have hv0 := (htLayerVerify_honest H (0 : Fin 5) 9 _ _ sk forsRoot root0 s0
                        (layerLeafIdx_lt pos (0 : Fin 5)) h0).2
                      have hv1 := (htLayerVerify_honest H (1 : Fin 5) 9 _ _ sk root0 root1 s1
                        (layerLeafIdx_lt pos (1 : Fin 5)) h1).2
                      have hv2 := (htLayerVerify_honest H (2 : Fin 5) 9 _ _ sk root1 root2 s2
                        (layerLeafIdx_lt pos (2 : Fin 5)) h2).2
                      have hv3 := (htLayerVerify_honest H (3 : Fin 5) 8 _ _ sk root2 root3 s3
                        (layerLeafIdx_lt pos (3 : Fin 5)) h3).2
                      have ⟨hr4, hv4⟩ := htLayerVerify_honest H (4 : Fin 5) 8 _ _ sk root3 root4 s4
                        (layerLeafIdx_lt pos (4 : Fin 5)) h4
                      rw [layerTreeIdx_top pos] at hr4
                      simp only [htVerify, evalWithAnswerFn_bind, hv0, hv1, hv2, hv3, hv4,
                        evalWithAnswerFn_pure, Option.some.injEq]
                      exact hr4

end ShrincsGolfCandidate.W3.Spec
