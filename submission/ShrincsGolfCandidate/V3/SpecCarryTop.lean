import ShrincsGolfCandidate.V3.SpecCarry

/-!
# B1 top level: structured signer, verifier, call counts and deterministic correctness

The B1 scheme is V3 with every hypertree layer replaced by the carry layer of `SpecCarry`
(`v3SignHtLayerCF` / `v3VerifyHtLayerCF`). The FTS part, the BGS part, the five raw counters and
every hash request are V3's. Only the WOTS acceptance test and the level-0 authentication node
change: the digest carries the low `htP l` bits of `auth 0`, which the signature stores cleared.
-/

namespace ShrincsGolfCandidate.V3.Spec

open ShrincsGolf Requests Digits BgsCode

/-- Index of the level-0 authentication node (the carried sibling). -/
def authZero (l : Fin 4) : Fin (htH l) := ⟨0, by fin_cases l <;> decide⟩

/-- The honest carry target of layer `l`, leaf `lf`, tree `ta`. -/
def htTargetCF (h : Hash) (skSeed : Node) (l : Fin 4) (ta : BitVec 64) (lf : Nat) : Nat :=
  carryTarget l (xmssAuthF h skSeed l ta lf (authZero l))

/-- B1 structured signer. -/
def v3SignStructCF (h : Hash) (sk : SecretKey) (msg : Message) : Option Sig := do
  let skSeed := skSeedOf sk
  let skPrf := skPrfOf sk
  let r := loNode (h (reqPrfMsg skPrf msg))
  let ctrFts ← findFtsCtrF h r msg
  let dec := decodeHMsg (h (reqHMsg ctrFts r msg))
  let tIdx := BitVec.ofNat 64 dec.treeIdx.val
  let uPath := bgsSignUPathF h skSeed tIdx dec.uIdx.val
  let bgs6 : Fin 7 → BgsRound6Sig := fun ri =>
    let ow := if h0 : ri.val = 0 then dec.uIdx.val else (dec.leaves6 ⟨ri.val - 1, by omega⟩).val
    bgsSignRound6F h skSeed tIdx ri ow (dec.leaves6 ri).val (dec.cws6 ri)
  let bgs7 := bgsSignRound5F h skSeed tIdx (dec.leaves6 ⟨6, by decide⟩).val dec.leaf7.val dec.cw7
  let rBgs := bgsRootF h skSeed tIdx
  let (ls0, r0) ← v3SignHtLayerCF h skSeed dec.treeIdx.val ⟨0, by decide⟩ rBgs
  let (ls1, r1) ← v3SignHtLayerCF h skSeed dec.treeIdx.val ⟨1, by decide⟩ r0
  let (ls2, r2) ← v3SignHtLayerCF h skSeed dec.treeIdx.val ⟨2, by decide⟩ r1
  let (ls3, _r3) ← v3SignHtLayerCF h skSeed dec.treeIdx.val ⟨3, by decide⟩ r2
  return {
    rand := r
    uPath := uPath
    bgs6 := bgs6
    bgs7 := bgs7
    ht := fun l => match l with
      | ⟨0, _⟩ => ls0
      | ⟨1, _⟩ => ls1
      | ⟨2, _⟩ => ls2
      | ⟨3, _⟩ => ls3
    ctrFts := BitVec.ofNat 25 ctrFts }

/-- B1 structured verifier. -/
def v3VerifyStructCF (h : Hash) (msg : Message) (pk : PublicKey) (sig : Sig) : Bool :=
  let ans := h (reqHMsg sig.ctrFts.toNat sig.rand msg)
  if !hmsgAccept ans then false
  else
    let dec := decodeHMsg ans
    let rBgs := bgsVerifyF h dec sig.uPath sig.bgs6 sig.bgs7
    match v3VerifyHtLayerCF h dec.treeIdx.val ⟨0, by decide⟩ (sig.ht ⟨0, by decide⟩) rBgs with
    | none => false
    | some r0 =>
      match v3VerifyHtLayerCF h dec.treeIdx.val ⟨1, by decide⟩ (sig.ht ⟨1, by decide⟩) r0 with
      | none => false
      | some r1 =>
        match v3VerifyHtLayerCF h dec.treeIdx.val ⟨2, by decide⟩ (sig.ht ⟨2, by decide⟩) r1 with
        | none => false
        | some r2 =>
          match v3VerifyHtLayerCF h dec.treeIdx.val ⟨3, by decide⟩ (sig.ht ⟨3, by decide⟩) r2 with
          | none => false
          | some r3 => decide (r3 = unpackNode16 pk)

/-- Deterministic signing compressions of the B1 machine: V3's `3,412,860` plus one repeated
sibling-leaf prepass per layer (`Σ_l (L_l w_l + 6) = 4,458`). -/
def SIGN_DET_COMPS_C : Nat := 3417318

/-- The B1 grinding predicate of layer `l` (target from the honest level-0 sibling). -/
def wotsGrindC (h : Hash) (skSeed : Node) (tIdx : Nat) (l : Fin 4) (cur : Node) (ctr : Nat) : Bool :=
  let ans := h (reqWotsDigest l.val (htLeafIdx tIdx l) ctr (htTreeAddr tIdx l) cur)
  wotsAcceptC l (ans.extractLsb' 0 64) (ans.extractLsb' 64 64)
    (htTargetCF h skSeed l (htTreeAddr tIdx l) (htLeafIdx tIdx l))

theorem findWotsCtrCF_eq (h : Hash) (skSeed : Node) (tIdx : Nat) (l : Fin 4) (cur : Node) :
    findWotsCtrCF h l (htLeafIdx tIdx l) (htTreeAddr tIdx l) cur
        (htTargetCF h skSeed l (htTreeAddr tIdx l) (htLeafIdx tIdx l)) =
      findCtrAux (wotsGrindC h skSeed tIdx l cur) (htGm l + 1) 0 := rfl

/-- Compression bound of the B1 signer (all non-grinding work plus every grinding trial). -/
def signCompBoundCF (h : Hash) (sk : SecretKey) (msg : Message) : Nat :=
  let skSeed := skSeedOf sk
  let skPrf := skPrfOf sk
  let r := loNode (h (reqPrfMsg skPrf msg))
  let sFts := findCtrSteps (fun ctr => hmsgAccept (h (reqHMsg ctr r msg))) (BGS_GM + 1) 0
  match findFtsCtrF h r msg with
  | none => 1 + sFts
  | some ctrFts =>
    let dec := decodeHMsg (h (reqHMsg ctrFts r msg))
    let tIdx := dec.treeIdx.val
    let rBgs := bgsRootF h skSeed (BitVec.ofNat 64 tIdx)
    let r0 := xmssRootF h skSeed ⟨0, by decide⟩ (htTreeAddr tIdx ⟨0, by decide⟩)
    let r1 := xmssRootF h skSeed ⟨1, by decide⟩ (htTreeAddr tIdx ⟨1, by decide⟩)
    let r2 := xmssRootF h skSeed ⟨2, by decide⟩ (htTreeAddr tIdx ⟨2, by decide⟩)
    let s0 := findCtrSteps (wotsGrindC h skSeed tIdx ⟨0, by decide⟩ rBgs) (htGm ⟨0, by decide⟩ + 1) 0
    let s1 := findCtrSteps (wotsGrindC h skSeed tIdx ⟨1, by decide⟩ r0) (htGm ⟨1, by decide⟩ + 1) 0
    let s2 := findCtrSteps (wotsGrindC h skSeed tIdx ⟨2, by decide⟩ r1) (htGm ⟨2, by decide⟩ + 1) 0
    let s3 := findCtrSteps (wotsGrindC h skSeed tIdx ⟨3, by decide⟩ r2) (htGm ⟨3, by decide⟩ + 1) 0
    SIGN_DET_COMPS_C + sFts + s0 + s1 + s2 + s3

/-- Exact raw hash call count of `v3VerifyStructCF` on accepting inputs (same constants as V3:
the carry decode is arithmetic only). -/
def verifyCallsCF (h : Hash) (msg : Message) (sig : Sig) : Nat :=
  let ans := h (reqHMsg sig.ctrFts.toNat sig.rand msg)
  if !hmsgAccept ans then 1
  else
    let dec := decodeHMsg ans
    let rBgs := bgsVerifyF h dec sig.uPath sig.bgs6 sig.bgs7
    491 +
    match v3VerifyHtLayerCF h dec.treeIdx.val ⟨0, by decide⟩ (sig.ht ⟨0, by decide⟩) rBgs with
    | none => 1
    | some r0 => 485 +
      match v3VerifyHtLayerCF h dec.treeIdx.val ⟨1, by decide⟩ (sig.ht ⟨1, by decide⟩) r0 with
      | none => 1
      | some r1 => 424 +
        match v3VerifyHtLayerCF h dec.treeIdx.val ⟨2, by decide⟩ (sig.ht ⟨2, by decide⟩) r1 with
        | none => 1
        | some r2 => 565 +
          match v3VerifyHtLayerCF h dec.treeIdx.val ⟨3, by decide⟩ (sig.ht ⟨3, by decide⟩) r2 with
          | none => 1
          | some _ => if htLeafIdx dec.treeIdx.val ⟨3, by decide⟩ < 256 then 421 else 420

/-- Exact raw hash call count of `v3SignStructCF` (stops on the first failed grind loop). The
deterministic segments are V3's: the spec computes the authentication path once. -/
def signCallsCF (h : Hash) (sk : SecretKey) (msg : Message) : Nat :=
  let skSeed := skSeedOf sk
  let skPrf := skPrfOf sk
  let r := loNode (h (reqPrfMsg skPrf msg))
  let sFts := findCtrSteps (fun ctr => hmsgAccept (h (reqHMsg ctr r msg))) (BGS_GM + 1) 0
  1 +
  match findFtsCtrF h r msg with
  | none => sFts
  | some ctrFts =>
    let dec := decodeHMsg (h (reqHMsg ctrFts r msg))
    let tIdx := dec.treeIdx.val
    let rBgs := bgsRootF h skSeed (BitVec.ofNat 64 tIdx)
    let s0 := findCtrSteps (wotsGrindC h skSeed tIdx ⟨0, by decide⟩ rBgs) (htGm ⟨0, by decide⟩ + 1) 0
    sFts + 759551 + s0 +
    match findCtrAux (wotsGrindC h skSeed tIdx ⟨0, by decide⟩ rBgs) (htGm ⟨0, by decide⟩ + 1) 0 with
    | none => 0
    | some _ =>
      let r0 := xmssRootF h skSeed ⟨0, by decide⟩ (htTreeAddr tIdx ⟨0, by decide⟩)
      let s1 := findCtrSteps (wotsGrindC h skSeed tIdx ⟨1, by decide⟩ r0) (htGm ⟨1, by decide⟩ + 1) 0
      581631 + s1 +
      match findCtrAux (wotsGrindC h skSeed tIdx ⟨1, by decide⟩ r0) (htGm ⟨1, by decide⟩ + 1) 0 with
      | none => 0
      | some _ =>
        let r1 := xmssRootF h skSeed ⟨1, by decide⟩ (htTreeAddr tIdx ⟨1, by decide⟩)
        let s2 := findCtrSteps (wotsGrindC h skSeed tIdx ⟨2, by decide⟩ r1) (htGm ⟨2, by decide⟩ + 1) 0
        993279 + s2 +
        match findCtrAux (wotsGrindC h skSeed tIdx ⟨2, by decide⟩ r1) (htGm ⟨2, by decide⟩ + 1) 0 with
        | none => 0
        | some _ =>
          let r2 := xmssRootF h skSeed ⟨2, by decide⟩ (htTreeAddr tIdx ⟨2, by decide⟩)
          let s3 := findCtrSteps (wotsGrindC h skSeed tIdx ⟨3, by decide⟩ r2) (htGm ⟨3, by decide⟩ + 1) 0
          676863 + s3 +
          match findCtrAux (wotsGrindC h skSeed tIdx ⟨3, by decide⟩ r2) (htGm ⟨3, by decide⟩ + 1) 0 with
          | none => 0
          | some _ => 389375

/-! ### Deterministic correctness -/

open private bgsVerifyTopClimbF_eq from ShrincsGolfCandidate.V3.LongSpec

/-- The BGS part of an honest signature verifies to the BGS root (V3's argument, unchanged). -/
theorem bgs_honest_root (h : Hash) (skSeed : Node) (dec : HMsgDecoded) :
    let tIdx := BitVec.ofNat 64 dec.treeIdx.val
    bgsVerifyF h dec (bgsSignUPathF h skSeed tIdx dec.uIdx.val)
      (fun ri =>
        let ow := if h0' : ri.val = 0 then dec.uIdx.val else (dec.leaves6 ⟨ri.val - 1, by omega⟩).val
        bgsSignRound6F h skSeed tIdx ri ow (dec.leaves6 ri).val (dec.cws6 ri))
      (bgsSignRound5F h skSeed tIdx (dec.leaves6 ⟨6, by decide⟩).val dec.leaf7.val dec.cw7) =
    bgsRootF h skSeed tIdx := by
  intro tIdx
  unfold bgsVerifyF
  have hrounds : ∀ k ≤ 8,
      bgsVerifyRoundsF h dec
        (fun ri =>
          let ow := if h0' : ri.val = 0 then dec.uIdx.val else (dec.leaves6 ⟨ri.val - 1, by omega⟩).val
          bgsSignRound6F h skSeed tIdx ri ow (dec.leaves6 ri).val (dec.cws6 ri))
        (bgsSignRound5F h skSeed tIdx (dec.leaves6 ⟨6, by decide⟩).val dec.leaf7.val dec.cw7) k =
      if hk : k = 0 then (0#64, 0#64, 0#1)
      else bgsRoundRootF h skSeed tIdx (8 - k)
        (if h8 : 8 - k = 0 then dec.uIdx.val else (dec.leaves6 ⟨8 - k - 1, by omega⟩).val) := by
    intro k
    induction k with
    | zero => intro _; simp [bgsVerifyRoundsF]
    | succ k ih =>
      intro hk
      have hk8 : k < 8 := by omega
      unfold bgsVerifyRoundsF
      rw [ih (by omega)]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceDIte, show ¬ (1 = 0) by decide, show 8 - 1 = 7 by decide,
          show ¬ (7 = 0) by decide]
        exact bgsVerifyRound5F_eq_of_lt h skSeed tIdx
          (dec.leaves6 ⟨6, by decide⟩).val dec.leaf7.val dec.leaf7.isLt dec.cw7
      · simp only [hk0, hk8, ↓reduceDIte, show ¬ (k + 1 = 0) by omega,
          show 8 - (k + 1) = 7 - k by omega]
        have hnr :
            bgsRoundRootF h skSeed tIdx (8 - k)
              (if h8 : 8 - k = 0 then dec.uIdx.val else (dec.leaves6 ⟨8 - k - 1, by omega⟩).val) =
            bgsNextRootsF h skSeed tIdx (7 - k) (dec.leaves6 ⟨7 - k, by omega⟩).val := by
          unfold bgsNextRootsF
          have hlt7 : 7 - k < 7 := by omega
          have hne8 : ¬ (8 - k = 0) := by omega
          simp only [hlt7, hne8, ↓reduceDIte, ↓reduceIte]
          have heq1 : 8 - k = 7 - k + 1 := by omega
          have heq2 : (⟨8 - k - 1, by omega⟩ : Fin 7) = ⟨7 - k, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq2, heq1]
        rw [hnr]
        exact bgsVerifyRound6F_eq_of_lt h skSeed tIdx ⟨7 - k, by omega⟩ _
          (dec.leaves6 ⟨7 - k, by omega⟩).val (dec.leaves6 _).isLt (dec.cws6 ⟨7 - k, by omega⟩)
  rw [hrounds 8 (le_refl _)]
  simp only [show ¬ (8 = 0) by decide, Nat.sub_self, ↓reduceDIte]
  rw [bgsVerifyTopClimbF_eq h skSeed tIdx dec.uIdx.val dec.uIdx.isLt 4 (le_refl _)]
  have hdiv16 : dec.uIdx.val / 2 ^ 4 = 0 := Nat.div_eq_of_lt (show dec.uIdx.val < 2 ^ 4 from dec.uIdx.isLt)
  rw [hdiv16, Nat.sub_self]
  rfl

/-- The root returned by an honest B1 layer is the XMSS root of its tree. -/
theorem v3SignHtLayerCF_root (h : Hash) (skSeed : Node) (treeIdx : Nat) (l : Fin 4) (cur : Node)
    (lsig : HtLayerSig l) (root : Node)
    (hs : v3SignHtLayerCF h skSeed treeIdx l cur = some (lsig, root)) :
    root = xmssRootF h skSeed l (htTreeAddr treeIdx l) := by
  unfold v3SignHtLayerCF at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  cases hfc : findWotsCtrCF h l (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) cur
      (carryTarget l (xmssAuthF h skSeed l (htTreeAddr treeIdx l) (htLeafIdx treeIdx l)
        ⟨0, by fin_cases l <;> decide⟩)) with
  | none => rw [hfc] at hs; simp at hs
  | some c =>
    rw [hfc] at hs; dsimp only at hs
    injection hs with hp
    exact ((Prod.mk.inj hp).2).symm

/-- Deterministic correctness of the B1 structured scheme. -/
theorem v3_correct_detC (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig)
    (hs : v3SignStructCF h sk msg = some sig) :
    v3VerifyStructCF h msg (v3KeygenF h sk) sig = true := by
  unfold v3SignStructCF at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  set skSeed := skSeedOf sk
  set skPrf := skPrfOf sk
  set r := loNode (h (reqPrfMsg skPrf msg))
  cases hfc : findFtsCtrF h r msg with
  | none => rw [hfc] at hs; simp at hs
  | some ctrFts =>
    rw [hfc] at hs; dsimp only at hs
    obtain ⟨hpass, -, hlt, -⟩ := findCtrAux_spec' _ (BGS_GM + 1) 0 ctrFts hfc
    have hfts_lt : ctrFts < 2 ^ 25 := by unfold BGS_GM at hlt; omega
    set dec := decodeHMsg (h (reqHMsg ctrFts r msg))
    set tIdx := BitVec.ofNat 64 dec.treeIdx.val
    set rBgs := bgsRootF h skSeed tIdx
    cases h0 : v3SignHtLayerCF h skSeed dec.treeIdx.val ⟨0, by decide⟩ rBgs with
    | none => rw [h0] at hs; simp at hs
    | some p0 =>
      rcases p0 with ⟨ls0, r0⟩
      rw [h0] at hs; dsimp only at hs
      cases h1 : v3SignHtLayerCF h skSeed dec.treeIdx.val ⟨1, by decide⟩ r0 with
      | none => rw [h1] at hs; simp at hs
      | some p1 =>
        rcases p1 with ⟨ls1, r1⟩
        rw [h1] at hs; dsimp only at hs
        cases h2 : v3SignHtLayerCF h skSeed dec.treeIdx.val ⟨2, by decide⟩ r1 with
        | none => rw [h2] at hs; simp at hs
        | some p2 =>
          rcases p2 with ⟨ls2, r2⟩
          rw [h2] at hs; dsimp only at hs
          cases h3 : v3SignHtLayerCF h skSeed dec.treeIdx.val ⟨3, by decide⟩ r2 with
          | none => rw [h3] at hs; simp at hs
          | some p3 =>
            rcases p3 with ⟨ls3, r3⟩
            rw [h3] at hs; dsimp only at hs
            injection hs with hsig
            subst hsig
            unfold v3VerifyStructCF
            dsimp only
            have hctreq : (BitVec.ofNat 25 ctrFts).toNat = ctrFts := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfts_lt]
            rw [hctreq, hpass]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [bgs_honest_root h skSeed dec]
            rw [v3VerifyHtLayerCF_sign h skSeed dec.treeIdx ⟨0, by decide⟩ rBgs ls0 r0 h0]; dsimp only
            rw [v3VerifyHtLayerCF_sign h skSeed dec.treeIdx ⟨1, by decide⟩ r0 ls1 r1 h1]; dsimp only
            rw [v3VerifyHtLayerCF_sign h skSeed dec.treeIdx ⟨2, by decide⟩ r1 ls2 r2 h2]; dsimp only
            rw [v3VerifyHtLayerCF_sign h skSeed dec.treeIdx ⟨3, by decide⟩ r2 ls3 r3 h3]; dsimp only
            have hr3 : r3 = xmssRootF h skSeed ⟨3, by decide⟩ 0#64 := by
              rw [v3SignHtLayerCF_root h skSeed _ _ _ _ _ h3]
              congr 1
              unfold htTreeAddr layerShift htH
              have hlt37 : dec.treeIdx.val < 2 ^ 37 :=
                lt_of_lt_of_le dec.treeIdx.isLt (by unfold HT_TOTAL_TREES; decide)
              have hdiv0 : dec.treeIdx.val / 2 ^ (28 + 9) = 0 := Nat.div_eq_of_lt hlt37
              rw [hdiv0]
            rw [hr3, v3KeygenF, unpackNode16_packNode16]
            simp [skSeed]


/-! ### The signer's output is carry-cleared -/

/-- A structured signature whose four carried sibling fields are zero (the wire omits them). -/
def CarryCleared (s : Sig) : Prop :=
  ∀ l : Fin 4, carryTarget l ((s.ht l).auth (authZero l)) = 0

theorem carryTarget_carryClear (l : Fin 4) (n : Node) : carryTarget l (carryClear l n) = 0 := by
  have hP : 0 < 2 ^ htP l := Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))
  have hlt : n.1.toNat / 2 ^ htP l * 2 ^ htP l < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.div_mul_le_self _ _) n.1.isLt
  simp only [carryTarget, carryClear, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mul_mod_left]

theorem v3SignHtLayerCF_cleared (h : Hash) (skSeed : Node) (treeIdx : Nat) (l : Fin 4) (cur : Node)
    (lsig : HtLayerSig l) (root : Node)
    (hs : v3SignHtLayerCF h skSeed treeIdx l cur = some (lsig, root)) :
    carryTarget l (lsig.auth (authZero l)) = 0 := by
  unfold v3SignHtLayerCF at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  cases hfc : findWotsCtrCF h l (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) cur
      (carryTarget l (xmssAuthF h skSeed l (htTreeAddr treeIdx l) (htLeafIdx treeIdx l)
        ⟨0, by fin_cases l <;> decide⟩)) with
  | none => rw [hfc] at hs; simp at hs
  | some c =>
    rw [hfc] at hs; dsimp only at hs
    injection hs with hp
    rw [← (Prod.mk.inj hp).1]
    simp only [authZero, Function.update_self]
    exact carryTarget_carryClear l _

theorem v3SignStructCF_cleared (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig)
    (hs : v3SignStructCF h sk msg = some sig) : CarryCleared sig := by
  unfold v3SignStructCF at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  set skSeed := skSeedOf sk
  set r := loNode (h (reqPrfMsg (skPrfOf sk) msg))
  cases hfc : findFtsCtrF h r msg with
  | none => rw [hfc] at hs; simp at hs
  | some ctrFts =>
    rw [hfc] at hs; dsimp only at hs
    set dec := decodeHMsg (h (reqHMsg ctrFts r msg))
    set rBgs := bgsRootF h skSeed (BitVec.ofNat 64 dec.treeIdx.val)
    cases h0 : v3SignHtLayerCF h skSeed dec.treeIdx.val ⟨0, by decide⟩ rBgs with
    | none => rw [h0] at hs; simp at hs
    | some p0 =>
      rcases p0 with ⟨ls0, r0⟩
      rw [h0] at hs; dsimp only at hs
      cases h1 : v3SignHtLayerCF h skSeed dec.treeIdx.val ⟨1, by decide⟩ r0 with
      | none => rw [h1] at hs; simp at hs
      | some p1 =>
        rcases p1 with ⟨ls1, r1⟩
        rw [h1] at hs; dsimp only at hs
        cases h2 : v3SignHtLayerCF h skSeed dec.treeIdx.val ⟨2, by decide⟩ r1 with
        | none => rw [h2] at hs; simp at hs
        | some p2 =>
          rcases p2 with ⟨ls2, r2⟩
          rw [h2] at hs; dsimp only at hs
          cases h3 : v3SignHtLayerCF h skSeed dec.treeIdx.val ⟨3, by decide⟩ r2 with
          | none => rw [h3] at hs; simp at hs
          | some p3 =>
            rcases p3 with ⟨ls3, r3⟩
            rw [h3] at hs; dsimp only at hs
            injection hs with hsig
            subst hsig
            intro l
            fin_cases l
            · exact v3SignHtLayerCF_cleared h _ _ _ _ _ _ h0
            · exact v3SignHtLayerCF_cleared h _ _ _ _ _ _ h1
            · exact v3SignHtLayerCF_cleared h _ _ _ _ _ _ h2
            · exact v3SignHtLayerCF_cleared h _ _ _ _ _ _ h3

end ShrincsGolfCandidate.V3.Spec
