import ShrincsGolfCandidate.M167_2832.Scheme

/-!
# `M167_2832` Exact Keygen & Universal Verifier Compression Counts (`SchemeCounts.lean`)

Proves:
- `compBlocks_keygenIdeal`: `compBlocks h (keygenIdeal sk) = KEYGEN_COMPS` (`392,639`)
- `compBlocks_buildL3HeapM_false`: `compBlocks h (buildL3HeapM skSeed false) = 392,638`
- `compBlocks_verifyIdeal_le`: `∀ h pk msg sig, compBlocks h (verifyIdeal pk msg sig) ≤ VERIFY_COMPS` (`2,322`)
-/

namespace ShrincsGolfCandidate.M167_2832.Scheme

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open scoped BigOperators

/-! ### Keygen & Upfront L3 Heap Exact Compression Count (`392,639` / `392,638`) -/

theorem compBlocks_htLeafOneChainM_none (h : Hash) (layer tree lf ch : Nat) (sd : Node) :
    compBlocks h (htLeafOneChainM layer tree lf ch none sd) = htW layer - 1 := by
  unfold htLeafOneChainM
  rw [compBlocks_bind, compBlocks_htChainM, compBlocks_pure, Nat.add_zero]

theorem compBlocks_htLeafPairsM_none (h : Hash) (skSeed : BitVec 128) (layer tree lf nPairs : Nat) :
    ∀ rem endsAcc midsAcc,
      compBlocks h (htLeafPairsM skSeed layer tree lf nPairs none rem endsAcc midsAcc) =
        ∑ j ∈ Finset.range rem,
          let pair := nPairs - (rem - j)
          1 + (if 2 * pair < htL layer then htW layer - 1 else 0) +
              (if 2 * pair + 1 < htL layer then htW layer - 1 else 0) := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [htLeafPairsM]
  | succ rem ih =>
    intro endsAcc midsAcc
    rw [htLeafPairsM, compBlocks_bind, compBlocks_hQuery, blocks_wirePrfHt]
    dsimp only
    by_cases hc0 : 2 * (nPairs - (rem + 1)) < htL layer <;>
    by_cases hc1 : 2 * (nPairs - (rem + 1)) + 1 < htL layer
    · simp only [hc0, hc1, ↓reduceIte, compBlocks_bind, compBlocks_htLeafOneChainM_none, ih,
        Finset.sum_range_succ', Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; omega
    · simp only [hc0, hc1, ↓reduceIte, compBlocks_bind, compBlocks_htLeafOneChainM_none,
        compBlocks_pure, ih, Finset.sum_range_succ', Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; omega
    · simp only [hc0, hc1, ↓reduceIte, compBlocks_bind, compBlocks_htLeafOneChainM_none,
        compBlocks_pure, ih, Finset.sum_range_succ', Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; omega
    · simp only [hc0, hc1, ↓reduceIte, compBlocks_bind, compBlocks_pure, ih,
        Finset.sum_range_succ', Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; omega

theorem compBlocks_htLeafM_none_3 (h : Hash) (skSeed : BitVec 128) (tree lf : Nat) :
    compBlocks h (htLeafM skSeed 3 tree lf none) = 941 := by
  unfold htLeafM
  rw [compBlocks_bind, compBlocks_htLeafPairsM_none]
  rcases evalWithAnswerFn h (htLeafPairsM skSeed 3 tree lf ((htL 3 + 1) / 2) none ((htL 3 + 1) / 2) [] []) with ⟨ends, mids⟩
  dsimp only
  rw [compBlocks_bind, compBlocks_hQuery, blocks_wireWotsLeaf, compBlocks_pure, Nat.add_zero]
  have hsum : (∑ j ∈ Finset.range ((htL 3 + 1) / 2),
      (1 + (if 2 * ((htL 3 + 1) / 2 - ((htL 3 + 1) / 2 - j)) < htL 3 then htW 3 - 1 else 0) +
           (if 2 * ((htL 3 + 1) / 2 - ((htL 3 + 1) / 2 - j)) + 1 < htL 3 then htW 3 - 1 else 0))) = 935 := by
    decide
  rw [hsum]; decide

theorem compBlocks_htPadLeafM (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat) :
    compBlocks h (htPadLeafM skSeed layer tree lf) = 7 := by
  unfold htPadLeafM
  rw [compBlocks_bind, compBlocks_hQuery, blocks_wirePrfHt, compBlocks_hQuery, blocks_wireWotsLeaf]
  rfl

private theorem buildL3LeavesM_blocks_len (h : Hash) (skSeed : BitVec 128) :
    ∀ rem acc,
      compBlocks h (buildL3LeavesM skSeed rem acc) =
        (∑ j ∈ Finset.range rem, if 512 - (rem - j) < htN 3 then 941 else 7) ∧
      (evalWithAnswerFn h (buildL3LeavesM skSeed rem acc)).length = acc.length + rem := by
  intro rem
  induction rem with
  | zero => intro acc; simp [buildL3LeavesM]
  | succ rem ih =>
    intro acc
    by_cases hi : 512 - (rem + 1) < htN 3
    · constructor
      · rw [buildL3LeavesM]; dsimp only
        rw [if_pos hi, compBlocks_bind, compBlocks_htLeafM_none_3, compBlocks_bind, compBlocks_pure,
          (ih _).1, Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; split_ifs <;> omega
      · rw [buildL3LeavesM]; dsimp only
        rw [if_pos hi, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
          (ih _).2, List.length_cons]; omega
    · constructor
      · rw [buildL3LeavesM]; dsimp only
        rw [if_neg hi, compBlocks_bind, compBlocks_htPadLeafM, (ih _).1, Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; split_ifs <;> omega
      · rw [buildL3LeavesM]; dsimp only
        rw [if_neg hi, evalWithAnswerFn_bind, (ih _).2, List.length_cons]; omega

private theorem htMerklePairL3M_blocks_len (h : Hash) (ht : Nat) :
    ∀ (cur : List Node) (idx : Nat) (acc : List Node),
      compBlocks h (htMerklePairL3M ht idx cur acc) = cur.length / 2 ∧
      (evalWithAnswerFn h (htMerklePairL3M ht idx cur acc)).length = acc.length + cur.length / 2 := by
  intro cur
  induction cur using List.twoStepInduction with
  | nil => intro idx acc; simp [htMerklePairL3M]
  | singleton x => intro idx acc; simp [htMerklePairL3M]
  | cons_cons l r rest ih =>
    intro idx acc
    have hrec := ih (idx + 1) (merkleNodeOf (h (wireH 3 0 idx ht l r)) :: acc)
    constructor
    · rw [htMerklePairL3M, compBlocks_bind, compBlocks_hQuery, blocks_wireH,
        evalWithAnswerFn_hQuery, hrec.1, List.length_cons, List.length_cons]; omega
    · rw [htMerklePairL3M, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery,
        hrec.2, List.length_cons, List.length_cons, List.length_cons]; omega

private theorem buildL3LevelsM_blocks (h : Hash) :
    ∀ rem ht cur acc, cur.length = 2 ^ (rem + 1) →
      compBlocks h (buildL3LevelsM rem ht cur acc) = 2 ^ (rem + 1) - 2 := by
  intro rem
  induction rem with
  | zero => intro ht cur acc _; simp [buildL3LevelsM]
  | succ rem ih =>
    intro ht cur acc hlen
    rw [buildL3LevelsM, compBlocks_bind]
    have hp := htMerklePairL3M_blocks_len h ht cur 0 []
    have hlenNxt : (evalWithAnswerFn h (htMerklePairL3M ht 0 cur [])).length = 2 ^ (rem + 1) := by
      rw [hp.2, List.length_nil, Nat.zero_add, hlen, pow_succ]; omega
    rw [hp.1, hlen, ih (ht + 1) _ _ hlenNxt, pow_succ]
    have hge : 2 ≤ 2 ^ (rem + 1) := by
      have : 1 ≤ 2 ^ rem := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ]; omega
    omega

private theorem sum_l3_leaves_blocks :
    (∑ j ∈ Finset.range 512, if 512 - (512 - j) < htN 3 then 941 else 7) = 392128 := by
  have hrew : (∑ j ∈ Finset.range 512, if 512 - (512 - j) < htN 3 then 941 else 7) =
      ∑ j ∈ Finset.range 512, if j < 416 then 941 else 7 := by
    apply Finset.sum_congr rfl; intro j hj
    have hjlt : j < 512 := Finset.mem_range.mp hj
    rw [show 512 - (512 - j) = j by omega]; rfl
  rw [hrew, Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  have h1 : (Finset.range 512).filter (fun j => j < 416) = Finset.range 416 := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have h2 : ((Finset.range 512).filter (fun j => ¬ j < 416)).card = 96 := by
    have hdisj : Disjoint ((Finset.range 512).filter (fun j => j < 416))
        ((Finset.range 512).filter (fun j => ¬ j < 416)) :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hunion := Finset.filter_union_filter_not_eq (p := fun j => j < 416) (Finset.range 512)
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, h1, Finset.card_range, Finset.card_range] at hcard
    omega
  rw [h1, Finset.card_range, h2]; decide

theorem compBlocks_buildL3HeapM_false (h : Hash) (skSeed : BitVec 128) :
    compBlocks h (buildL3HeapM skSeed false) = 392638 := by
  unfold buildL3HeapM
  have hl := buildL3LeavesM_blocks_len h skSeed 512 []
  have hlen0 : (evalWithAnswerFn h (buildL3LeavesM skSeed 512 [])).length = 2 ^ (8 + 1) := by
    rw [hl.2, List.length_nil]; decide
  rw [compBlocks_bind, hl.1, compBlocks_bind, buildL3LevelsM_blocks h 8 0 _ _ hlen0]
  simp only [Bool.false_eq_true, ↓reduceIte, compBlocks_pure, Nat.add_zero]
  rw [sum_l3_leaves_blocks]; decide

theorem compBlocks_buildL3HeapM_true (h : Hash) (skSeed : BitVec 128) :
    compBlocks h (buildL3HeapM skSeed true) = KEYGEN_COMPS := by
  unfold buildL3HeapM
  have hl := buildL3LeavesM_blocks_len h skSeed 512 []
  have hlen0 : (evalWithAnswerFn h (buildL3LeavesM skSeed 512 [])).length = 2 ^ (8 + 1) := by
    rw [hl.2, List.length_nil]; decide
  rw [compBlocks_bind, hl.1, compBlocks_bind, buildL3LevelsM_blocks h 8 0 _ _ hlen0]
  simp only [↓reduceIte, compBlocks_bind, compBlocks_hQuery, blocks_wireH, compBlocks_pure, Nat.add_zero]
  rw [sum_l3_leaves_blocks]; decide

theorem compBlocks_keygenIdeal (h : Hash) (sk : SecretKey) :
    compBlocks h (keygenIdeal sk) = KEYGEN_COMPS := by
  unfold keygenIdeal
  rw [compBlocks_bind, compBlocks_buildL3HeapM_true]
  rcases evalWithAnswerFn h (buildL3HeapM (skSeedOf sk) true) with ⟨_, pkOpt⟩
  dsimp only; rw [compBlocks_pure, Nat.add_zero]

/-! ### Universal Verifier Compression Bound (`≤ 2,322` blocks for EVERY `h, pk, msg, sig`) -/

private theorem unrankL_sum3 (rk : Fin BGS_NL) :
    (unrankL rk.val).getD 0 0 + (unrankL rk.val).getD 1 0 + (unrankL rk.val).getD 2 0 = BGS_EL := by
  have h := BgsCode.rLDigit_sum rk
  rw [Fin.sum_univ_three] at h
  exact h

private theorem unrankM_sum4 (rk : Fin BGS_NM) :
    (unrankM rk.val).getD 0 0 + (unrankM rk.val).getD 1 0 +
      (unrankM rk.val).getD 2 0 + (unrankM rk.val).getD 3 0 = BGS_EM := by
  have h := BgsCode.rMDigit_sum rk
  rw [Fin.sum_univ_four] at h
  exact h

private theorem unrank0_sum4 (rk : Fin BGS_N0) :
    (unrank0 rk.val).getD 0 0 + (unrank0 rk.val).getD 1 0 +
      (unrank0 rk.val).getD 2 0 + (unrank0 rk.val).getD 3 0 = BGS_E0 := by
  have h := BgsCode.r0Digit_sum rk
  rw [Fin.sum_univ_four] at h
  exact h

theorem compBlocks_bgsVerifyOwnerClimbM (h : Hash) (pos ri owner L : Nat) (eds : List Node) (ds : List Nat) :
    ∀ rem k idx cur,
      compBlocks h (bgsVerifyOwnerClimbM pos ri owner L eds ds rem k idx cur) =
        ∑ j ∈ Finset.range rem, (bgsRoundCap ri (L - 1 - (k + j)) + ds.getD (L - 1 - (k + j)) 0 + 1) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [bgsVerifyOwnerClimbM]
  | succ rem ih =>
    intro k idx cur
    rw [bgsVerifyOwnerClimbM, compBlocks_bind, compBlocks_bgsGuardChainM,
      compBlocks_bind, compBlocks_bgsGuardChainM,
      compBlocks_bind, compBlocks_hQuery, blocks_wireBgsNode, ih, Finset.sum_range_succ']
    have hsumEq : (∑ x ∈ Finset.range rem, (bgsRoundCap ri (L - 1 - (k + 1 + x)) + ds.getD (L - 1 - (k + 1 + x)) 0 + 1)) =
        ∑ x ∈ Finset.range rem, (bgsRoundCap ri (L - 1 - (k + (x + 1))) + ds.getD (L - 1 - (k + (x + 1))) 0 + 1) := by
      apply Finset.sum_congr rfl; intro x _
      rw [show k + 1 + x = k + (x + 1) by omega]
    rw [hsumEq]; simp only [Nat.add_zero]; omega

theorem compBlocks_bgsVerifyRoundM_11 (h : Hash) (gd : GoodDigest) (p : ParsedSig) (childRoot : Node) :
    compBlocks h (bgsVerifyRoundM gd p 11 childRoot) = 49 := by
  unfold bgsVerifyRoundM
  have hsum := unrankL_sum3 gd.rk11
  have hds : gd.roundDigits 11 = BgsCode.unrankL gd.rk11.val := rfl
  simp only [↓reduceIte, compBlocks_bind, compBlocks_bgsGuardChainM, compBlocks_bgsVerifyOwnerClimbM,
    bgsRoundL, hds]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, Nat.reduceSub,
    bgsRoundCap, show (11 : Nat) ≠ 0 by decide, ↓reduceIte, capL, BGS_EL] at hsum ⊢
  omega

theorem compBlocks_bgsVerifyRoundM_mid (h : Hash) (gd : GoodDigest) (p : ParsedSig)
    {ri : Nat} (h1 : 1 ≤ ri) (h10 : ri ≤ 10) (childRoot : Node) :
    compBlocks h (bgsVerifyRoundM gd p ri childRoot) = 42 := by
  unfold bgsVerifyRoundM
  have hr11 : ri ≠ 11 := by omega
  have hr0 : ri ≠ 0 := by omega
  have hsub : ri - 1 < 10 := by omega
  have hsum := unrankM_sum4 (gd.rkM ⟨ri - 1, hsub⟩)
  have hds : gd.roundDigits ri = BgsCode.unrankM (gd.rkM ⟨ri - 1, hsub⟩).val := by
    unfold GoodDigest.roundDigits; simp [hr0, hr11, hsub]
  simp only [hr11, ↓reduceIte, compBlocks_bind, compBlocks_hQuery, blocks_wireBgsLeafGL,
    compBlocks_pure, compBlocks_bgsVerifyOwnerClimbM, bgsRoundL, hds]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, Nat.reduceSub,
    bgsRoundCap, hr0, hr11, ↓reduceIte, capM, BGS_EM] at hsum ⊢
  omega

theorem compBlocks_bgsVerifyRoundM_0 (h : Hash) (gd : GoodDigest) (p : ParsedSig) (childRoot : Node) :
    compBlocks h (bgsVerifyRoundM gd p 0 childRoot) = 53 := by
  unfold bgsVerifyRoundM
  have hsum := unrank0_sum4 gd.rk0
  have hds : gd.roundDigits 0 = BgsCode.unrank0 gd.rk0.val := rfl
  simp only [show (0 : Nat) ≠ 11 by decide, ↓reduceIte, compBlocks_bind, compBlocks_hQuery,
    blocks_wireBgsLeafGL, compBlocks_pure, compBlocks_bgsVerifyOwnerClimbM, bgsRoundL, hds]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, Nat.reduceSub,
    bgsRoundCap, ↓reduceIte, cap0, BGS_E0] at hsum ⊢
  omega

theorem compBlocks_bgsVerifyMerkleM (h : Hash) (pos : Nat) :
    ∀ auth k idx cur, compBlocks h (bgsVerifyMerkleM pos k idx auth cur) = auth.length := by
  intro auth
  induction auth with
  | nil => intro _ _ _; rfl
  | cons sib rest ih =>
    intro k idx cur
    rw [bgsVerifyMerkleM, compBlocks_bind, compBlocks_hQuery, blocks_wireBgsMerkle, ih, List.length_cons]
    omega

theorem compBlocks_bgsVerifyFtsM (h : Hash) (gd : GoodDigest) (p : ParsedSig) :
    compBlocks h (bgsVerifyFtsM gd p) = 525 := by
  unfold bgsVerifyFtsM
  have hrounds : compBlocks h (bgsVerifyRoundsM gd p BGS_ROUNDS 0) = 522 := by
    change compBlocks h (bgsVerifyRoundsM gd p 12 0) = 522
    have hmid : ∀ rem cur, rem ≤ 10 →
        compBlocks h (bgsVerifyRoundsM gd p (rem + 1) cur) = 53 + 42 * rem := by
      intro rem
      induction rem with
      | zero =>
        intro cur _
        rw [bgsVerifyRoundsM, compBlocks_bind, compBlocks_bgsVerifyRoundM_0, bgsVerifyRoundsM, compBlocks_pure]
      | succ rem ih =>
        intro cur hle
        rw [bgsVerifyRoundsM, compBlocks_bind, compBlocks_bgsVerifyRoundM_mid _ _ _ (by omega) (by omega),
          ih _ (by omega)]
        omega
    rw [show (12 : Nat) = 11 + 1 from rfl, bgsVerifyRoundsM, compBlocks_bind,
      compBlocks_bgsVerifyRoundM_11, hmid 10 _ le_rfl]
  rw [compBlocks_bind, hrounds, compBlocks_bind, compBlocks_bgsVerifyMerkleM, compBlocks_pure]
  simp [sliceMerkle, BGS_U_LOG]

theorem compBlocks_htVerifyChainsM (h : Hash) (ly tree lf s1i chainOff : Nat)
    (wdigs : WotsDigits) (p : ParsedSig) :
    ∀ rem c off acc,
      compBlocks h (htVerifyChainsM ly tree lf s1i chainOff wdigs p rem c off acc) =
        ∑ j ∈ Finset.range rem, wotsNat wdigs (c + j) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [htVerifyChainsM]
  | succ rem ih =>
    intro c off acc
    rw [htVerifyChainsM, compBlocks_bind, compBlocks_htChainM, ih, Finset.sum_range_succ']
    have hsumEq : (∑ x ∈ Finset.range rem, wotsNat wdigs (c + 1 + x)) =
        ∑ x ∈ Finset.range rem, wotsNat wdigs (c + (x + 1)) := by
      apply Finset.sum_congr rfl; intro x _; congr 1; omega
    rw [hsumEq, Nat.add_zero]; omega

private theorem sum_wotsNat_eq_htV {ly : Nat} {v : WotsDigits} (hv : wotsValidX ly v) :
    (∑ j ∈ Finset.range (htL ly), wotsNat v (0 + j)) = htV ly := by
  have hL22 := htL_le_22 ly
  obtain ⟨⟨_, hzero, hsum⟩, _⟩ := hv
  rw [← hsum]; unfold wotsSum
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin 22 => i.val < htL ly) (Finset.subset_univ _)]
  · refine Finset.sum_bij (fun j hj => ⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hL22⟩)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩)
      (fun _ _ _ _ h => Fin.mk.inj_iff.mp h)
      (fun i hi => ⟨i.val, Finset.mem_range.mpr (Finset.mem_filter.mp hi).2, Fin.ext rfl⟩)
      (fun j hj => by
        have hlt : j < 22 := lt_of_lt_of_le (Finset.mem_range.mp hj) hL22
        simp [wotsNat, hlt])
  · intro i _ hi; exact hzero i (by simp at hi; omega)

theorem compBlocks_htVerifyClimbM (h : Hash) (ly tree : Nat) (authList : List Node) :
    ∀ rem k idx cur lastRaw,
      compBlocks h (htVerifyClimbM ly tree authList rem k idx cur lastRaw) = rem := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _; rfl
  | succ rem ih =>
    intro k idx cur lastRaw
    rw [htVerifyClimbM, compBlocks_bind, compBlocks_hQuery, blocks_wireH, ih]; omega

theorem compBlocks_verifyHtLayerM_le (h : Hash) (gd : GoodDigest) (p : ParsedSig) (authTop : Node)
    (ly : Nat) (hly : ly < 4) (curLeft curRight : Node) :
    compBlocks h (verifyHtLayerM gd p authTop ly hly curLeft curRight) ≤
      1 + htV ly + WOTS_LEAF_BLOCKS + (if ly < 3 then htHeight ly - 1 else htHeight 3) := by
  unfold verifyHtLayerM
  rw [compBlocks_bind, compBlocks_hQuery, blocks_wireHWots, evalWithAnswerFn_hQuery]
  cases hdec : decodeHWotsCarry ly (h (wireHWots ly (htTree ly gd.posNat) (gd.htLeafAt ly) (p.rHt ⟨ly, hly⟩) curLeft curRight)) with
  | none => dsimp only; rw [compBlocks_pure]; omega
  | some pr =>
    rcases pr with ⟨wdigs, tDec⟩
    have hval : wotsValidX ly wdigs := ((decodeHWotsCarry_some_iff ly _ wdigs tDec).mp hdec).1
    dsimp only
    cases ha0 : auth0Reconstruct ly (p.auth0Rem ⟨ly, hly⟩) tDec with
    | none => dsimp only; rw [compBlocks_pure]; omega
    | some auth0 =>
      dsimp only
      rw [compBlocks_bind, compBlocks_htVerifyChainsM, sum_wotsNat_eq_htV hval,
        compBlocks_bind, compBlocks_hQuery, blocks_wireWotsLeaf]
      by_cases hlt3 : ly < 3
      · rw [if_pos hlt3, if_pos hlt3, compBlocks_bind, compBlocks_htVerifyClimbM]
        rcases evalWithAnswerFn h (htVerifyClimbM ly _ _ _ _ _ _ _) with ⟨curH, _⟩
        dsimp only; rw [compBlocks_pure]; omega
      · rw [if_neg hlt3, if_neg hlt3, compBlocks_bind, compBlocks_htVerifyClimbM]
        rcases evalWithAnswerFn h (htVerifyClimbM 3 _ _ _ _ _ _ _) with ⟨_, finalRaw⟩
        dsimp only; rw [compBlocks_pure]; simp only [htHeight]; omega

theorem compBlocks_verifyIdeal_le (h : Hash) (pk : PublicKey) (msg : Message) (sig : Sig) :
    compBlocks h (verifyIdeal pk msg sig) ≤ VERIFY_COMPS := by
  unfold verifyIdeal
  cases hsig : decodeSig sig with
  | none => dsimp only; rw [compBlocks_pure]; decide
  | some p =>
    dsimp only
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireHMsg, evalWithAnswerFn_hQuery]
    cases hmsg : decodeHMsgCarry (h (wireHMsg p.r msg)) with
    | none => dsimp only; rw [compBlocks_pure]; decide
    | some pr =>
      rcases pr with ⟨gd, carryMsg⟩
      dsimp only
      cases htop : authTopReconstruct p.authTopRem carryMsg with
      | none => dsimp only; rw [compBlocks_pure]; decide
      | some authTop =>
        dsimp only
        rw [compBlocks_bind, compBlocks_bgsVerifyFtsM]
        rcases evalWithAnswerFn h (bgsVerifyFtsM gd p) with ⟨bgsL, bgsR⟩
        dsimp only
        rw [compBlocks_bind]
        have h0 := compBlocks_verifyHtLayerM_le h gd p authTop 0 (by decide) bgsL bgsR
        cases evalWithAnswerFn h (verifyHtLayerM gd p authTop 0 (by decide) bgsL bgsR) with
        | none => dsimp only; rw [compBlocks_pure]; simp only [htV, htHeight, WOTS_LEAF_BLOCKS, VERIFY_COMPS, Nat.reduceLT, ↓reduceIte] at h0 ⊢; omega
        | some r0 =>
          rcases r0 with ⟨⟨l0, r0n⟩, _⟩
          dsimp only; rw [compBlocks_bind]
          have h1 := compBlocks_verifyHtLayerM_le h gd p authTop 1 (by decide) l0 r0n
          cases evalWithAnswerFn h (verifyHtLayerM gd p authTop 1 (by decide) l0 r0n) with
          | none => dsimp only; rw [compBlocks_pure]; simp only [htV, htHeight, WOTS_LEAF_BLOCKS, VERIFY_COMPS, Nat.reduceLT, ↓reduceIte] at h0 h1 ⊢; omega
          | some r1 =>
            rcases r1 with ⟨⟨l1, r1n⟩, _⟩
            dsimp only; rw [compBlocks_bind]
            have h2 := compBlocks_verifyHtLayerM_le h gd p authTop 2 (by decide) l1 r1n
            cases evalWithAnswerFn h (verifyHtLayerM gd p authTop 2 (by decide) l1 r1n) with
            | none => dsimp only; rw [compBlocks_pure]; simp only [htV, htHeight, WOTS_LEAF_BLOCKS, VERIFY_COMPS, Nat.reduceLT, ↓reduceIte] at h0 h1 h2 ⊢; omega
            | some r2 =>
              rcases r2 with ⟨⟨l2, r2n⟩, _⟩
              dsimp only; rw [compBlocks_bind]
              have h3 := compBlocks_verifyHtLayerM_le h gd p authTop 3 (by decide) l2 r2n
              cases evalWithAnswerFn h (verifyHtLayerM gd p authTop 3 (by decide) l2 r2n) with
              | none => dsimp only; rw [compBlocks_pure]; simp only [htV, htHeight, WOTS_LEAF_BLOCKS, VERIFY_COMPS, Nat.reduceLT, ↓reduceIte] at h0 h1 h2 h3 ⊢; omega
              | some r3 =>
                rcases r3 with ⟨_, finalRaw⟩
                dsimp only; rw [compBlocks_pure]
                simp only [htV, htHeight, WOTS_LEAF_BLOCKS, VERIFY_COMPS, Nat.reduceLT, ↓reduceIte] at h0 h1 h2 h3 ⊢
                omega

end ShrincsGolfCandidate.M167_2832.Scheme
