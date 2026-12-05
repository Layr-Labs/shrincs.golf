import ShrincsGolfCandidate.V3.Spec

/-!
# Grouped counter recovery (functional specification, `S = 2,932 B`)

The short wire carries, for each of the five grinding sites, a 14-bit low group index and a
joint 24-bit 5D colexicographic simplex rank (`T = 64`, `k = 8`). The structured signature
`decodeSig w` has every counter set to the base `8 * g` of its group. The verifier checks
`validShort w` (`rank < 11,238,513`) and recovers each full counter as the first candidate
`8 * g + j` (`j < 8`) whose answer passes the site's acceptance test.
-/

namespace ShrincsGolfCandidate.V3.Spec

open ShrincsGolf Requests Digits BgsCode

/-- Candidate group size of the FTS (`H_MSG`) counter. -/
def kFts : Nat := 10

/-- Candidate group size of hypertree layer `l`: `[10, 15, 12, 14]`. -/
def kHt : Fin 4 → Nat
  | ⟨0, _⟩ => 6
  | ⟨1, _⟩ => 9
  | ⟨2, _⟩ => 7
  | ⟨3, _⟩ => 9

theorem kHt_pos (l : Fin 4) : 0 < kHt l := by
  fin_cases l <;> decide

/-- The `H_MSG` acceptance test at counter `c`. -/
def ftsPass (h : Hash) (r : Node) (msg : Message) (c : Nat) : Bool :=
  hmsgAccept (h (reqHMsg c r msg))

/-- The WOTS digest acceptance test of layer `l` at counter `c` under child root `cur`. -/
def wotsPass (h : Hash) (t : Nat) (l : Fin 4) (cur : Node) (c : Nat) : Bool :=
  wotsAnswer l (h (reqWotsDigest l.val (htLeafIdx t l) c (htTreeAddr t l) cur))

/-- Replace the counter of a layer signature. -/
def withCtr {l : Fin 4} (ls : HtLayerSig l) (c : Nat) : HtLayerSig l :=
  { ls with ctr := BitVec.ofNat (htCtrBits l) c }

/-- Recovered counter of layer `l` (first passing candidate of the group based at `ls.ctr`). -/
def layerRecCtr (h : Hash) (t : Nat) (l : Fin 4) (ls : HtLayerSig l) (cur : Node) : Option Nat :=
  findCtrAux (wotsPass h t l cur) (kHt l) ls.ctr.toNat

/-- Layer verification after counter recovery. -/
def v3VerifyHtLayerRecF (h : Hash) (t : Nat) (l : Fin 4) (ls : HtLayerSig l) (cur : Node) :
    Option Node :=
  match layerRecCtr h t l ls cur with
  | none => none
  | some c => v3VerifyHtLayerF h t l (withCtr ls c) cur

/-- Recovered FTS counter (first passing candidate of the group based at `sig.ctrFts`). -/
def ftsRecCtr (h : Hash) (msg : Message) (sig : Sig) : Option Nat :=
  findCtrAux (ftsPass h sig.rand msg) kFts sig.ctrFts.toNat

/-- The recovering verifier on a base signature (machine control-flow order). -/
def v3VerifyRecF (h : Hash) (msg : Message) (pk : PublicKey) (sig : Sig) : Bool :=
  match ftsRecCtr h msg sig with
  | none => false
  | some c =>
    let dec := decodeHMsg (h (reqHMsg c sig.rand msg))
    let rBgs := bgsVerifyF h dec sig.uPath sig.bgs6 sig.bgs7
    if !bgsCanonical dec sig.bgs6 sig.bgs7 then false
    else
      match v3VerifyHtLayerRecF h dec.treeIdx.val ⟨0, by decide⟩ (sig.ht ⟨0, by decide⟩) rBgs with
      | none => false
      | some r0 =>
        match v3VerifyHtLayerRecF h dec.treeIdx.val ⟨1, by decide⟩ (sig.ht ⟨1, by decide⟩) r0 with
        | none => false
        | some r1 =>
          match v3VerifyHtLayerRecF h dec.treeIdx.val ⟨2, by decide⟩ (sig.ht ⟨2, by decide⟩) r1 with
          | none => false
          | some r2 =>
            match v3VerifyHtLayerRecF h dec.treeIdx.val ⟨3, by decide⟩ (sig.ht ⟨3, by decide⟩) r2 with
            | none => false
            | some r3 => decide (r3 = unpackNode16 pk)

/-- Short-wire verifier (`Bytes 2934`): checks `validShort w` (`rank < 11,238,513`) before running `v3VerifyRecF`. -/
def v3VerifyShortF (h : Hash) (msg : Message) (pk : PublicKey) (w : Short) : Bool :=
  decide (validShort w) && v3VerifyRecF h msg pk (decodeSig w)

/-- Raw hash calls of the recovering verifier: exact on every accepted run, lower bound otherwise. -/
def verifyRecCallsF (h : Hash) (msg : Message) (sig : Sig) : Nat :=
  match ftsRecCtr h msg sig with
  | none => 1
  | some c =>
    let dec := decodeHMsg (h (reqHMsg c sig.rand msg))
    let t := dec.treeIdx.val
    let rBgs := bgsVerifyF h dec sig.uPath sig.bgs6 sig.bgs7
    if !bgsCanonical dec sig.bgs6 sig.bgs7 then (c - sig.ctrFts.toNat) + 483
    else
      (c - sig.ctrFts.toNat) + 483 +
      match layerRecCtr h t ⟨0, by decide⟩ (sig.ht ⟨0, by decide⟩) rBgs with
      | none => 1
      | some c0 =>
        match v3VerifyHtLayerF h t ⟨0, by decide⟩ (withCtr (sig.ht ⟨0, by decide⟩) c0) rBgs with
        | none => 1
        | some r0 => (c0 - (sig.ht ⟨0, by decide⟩).ctr.toNat) + 464 +
          match layerRecCtr h t ⟨1, by decide⟩ (sig.ht ⟨1, by decide⟩) r0 with
          | none => 1
          | some c1 =>
            match v3VerifyHtLayerF h t ⟨1, by decide⟩ (withCtr (sig.ht ⟨1, by decide⟩) c1) r0 with
            | none => 1
            | some r1 => (c1 - (sig.ht ⟨1, by decide⟩).ctr.toNat) + 429 +
              match layerRecCtr h t ⟨2, by decide⟩ (sig.ht ⟨2, by decide⟩) r1 with
              | none => 1
              | some c2 =>
                match v3VerifyHtLayerF h t ⟨2, by decide⟩ (withCtr (sig.ht ⟨2, by decide⟩) c2) r1 with
                | none => 1
                | some r2 => (c2 - (sig.ht ⟨2, by decide⟩).ctr.toNat) + 545 +
                  match layerRecCtr h t ⟨3, by decide⟩ (sig.ht ⟨3, by decide⟩) r2 with
                  | none => 1
                  | some c3 =>
                    match v3VerifyHtLayerF h t ⟨3, by decide⟩ (withCtr (sig.ht ⟨3, by decide⟩) c3) r2 with
                    | none => 1
                    | some _ => (c3 - (sig.ht ⟨3, by decide⟩).ctr.toNat) +
                        (419 + xmssMergeCount ⟨3, by decide⟩ (htLeafIdx t ⟨3, by decide⟩))

/-- Assemble the four layer signatures. -/
def htOf (l0 : HtLayerSig ⟨0, by decide⟩) (l1 : HtLayerSig ⟨1, by decide⟩)
    (l2 : HtLayerSig ⟨2, by decide⟩) (l3 : HtLayerSig ⟨3, by decide⟩) : (l : Fin 4) → HtLayerSig l
  | ⟨0, _⟩ => l0
  | ⟨1, _⟩ => l1
  | ⟨2, _⟩ => l2
  | ⟨3, _⟩ => l3

theorem htOf_zero (l0 : HtLayerSig ⟨0, by decide⟩) (l1 : HtLayerSig ⟨1, by decide⟩)
    (l2 : HtLayerSig ⟨2, by decide⟩) (l3 : HtLayerSig ⟨3, by decide⟩) : htOf l0 l1 l2 l3 0 = l0 := rfl
theorem htOf_one (l0 : HtLayerSig ⟨0, by decide⟩) (l1 : HtLayerSig ⟨1, by decide⟩)
    (l2 : HtLayerSig ⟨2, by decide⟩) (l3 : HtLayerSig ⟨3, by decide⟩) : htOf l0 l1 l2 l3 1 = l1 := rfl
theorem htOf_two (l0 : HtLayerSig ⟨0, by decide⟩) (l1 : HtLayerSig ⟨1, by decide⟩)
    (l2 : HtLayerSig ⟨2, by decide⟩) (l3 : HtLayerSig ⟨3, by decide⟩) : htOf l0 l1 l2 l3 2 = l2 := rfl
theorem htOf_three (l0 : HtLayerSig ⟨0, by decide⟩) (l1 : HtLayerSig ⟨1, by decide⟩)
    (l2 : HtLayerSig ⟨2, by decide⟩) (l3 : HtLayerSig ⟨3, by decide⟩) : htOf l0 l1 l2 l3 3 = l3 := rfl

/-- Layer signature with its recovered counter (the base counter if no candidate passes). -/
def recLayer (h : Hash) (t : Nat) (l : Fin 4) (ls : HtLayerSig l) (cur : Node) : HtLayerSig l :=
  withCtr ls ((layerRecCtr h t l ls cur).getD ls.ctr.toNat)

/-- The full structured signature found by the recovery. -/
def recoveredSig (h : Hash) (msg : Message) (sig : Sig) : Sig :=
  let c := (ftsRecCtr h msg sig).getD sig.ctrFts.toNat
  let dec := decodeHMsg (h (reqHMsg c sig.rand msg))
  let t := dec.treeIdx.val
  let rBgs := bgsVerifyF h dec sig.uPath sig.bgs6 sig.bgs7
  let l0 := recLayer h t ⟨0, by decide⟩ (sig.ht ⟨0, by decide⟩) rBgs
  let r0 := (v3VerifyHtLayerF h t ⟨0, by decide⟩ l0 rBgs).getD rBgs
  let l1 := recLayer h t ⟨1, by decide⟩ (sig.ht ⟨1, by decide⟩) r0
  let r1 := (v3VerifyHtLayerF h t ⟨1, by decide⟩ l1 r0).getD rBgs
  let l2 := recLayer h t ⟨2, by decide⟩ (sig.ht ⟨2, by decide⟩) r1
  let r2 := (v3VerifyHtLayerF h t ⟨2, by decide⟩ l2 r1).getD rBgs
  let l3 := recLayer h t ⟨3, by decide⟩ (sig.ht ⟨3, by decide⟩) r2
  { sig with ctrFts := BitVec.ofNat 26 c, ht := htOf l0 l1 l2 l3 }

/-- Counter headroom of a base signature: every candidate fits its counter field. -/
def BaseOk (sig : Sig) : Prop :=
  sig.ctrFts.toNat + kFts ≤ 2 ^ 26 ∧ ∀ l : Fin 4, (sig.ht l).ctr.toNat + kHt l ≤ 2 ^ htCtrBits l

/-! ### `findCtrAux` facts -/

theorem findCtrAux_spec' (pred : Nat → Bool) :
    ∀ (fuel ctr x : Nat), findCtrAux pred fuel ctr = some x →
      pred x = true ∧ ctr ≤ x ∧ x < ctr + fuel ∧ ∀ y, ctr ≤ y → y < x → pred y = false
  | 0, _, _, h => by simp [findCtrAux] at h
  | fuel + 1, ctr, x, h => by
    unfold findCtrAux at h
    split_ifs at h with hp
    · injection h with hx; subst hx
      exact ⟨hp, le_refl _, by omega, fun y hy hyx => by omega⟩
    · have ih := findCtrAux_spec' pred fuel (ctr + 1) x h
      refine ⟨ih.1, by omega, by omega, fun y hy hyx => ?_⟩
      rcases Nat.eq_or_lt_of_le hy with rfl | hlt
      · simpa using hp
      · exact ih.2.2.2 y hlt hyx

theorem findCtrAux_none' (pred : Nat → Bool) :
    ∀ (fuel ctr : Nat), findCtrAux pred fuel ctr = none → ∀ y, ctr ≤ y → y < ctr + fuel → pred y = false
  | 0, _, _, y, hy, hlt => by omega
  | fuel + 1, ctr, h, y, hy, hlt => by
    unfold findCtrAux at h
    split_ifs at h with hp
    rcases Nat.eq_or_lt_of_le hy with rfl | hlt'
    · simpa using hp
    · exact findCtrAux_none' pred fuel (ctr + 1) h y hlt' (by omega)

theorem findCtrAux_some_of (pred : Nat → Bool) :
    ∀ (fuel ctr x : Nat), ctr ≤ x → x < ctr + fuel → pred x = true →
      (∀ y, ctr ≤ y → y < x → pred y = false) → findCtrAux pred fuel ctr = some x
  | 0, _, _, _, hx, _, _ => by omega
  | fuel + 1, ctr, x, hcx, hx, hp, hbefore => by
    unfold findCtrAux
    by_cases hc : pred ctr = true
    · have : ctr = x := by
        rcases Nat.eq_or_lt_of_le hcx with h | h
        · exact h
        · have := hbefore ctr (le_refl _) h; simp [hc] at this
      subst this; simp [hc]
    · rw [if_neg hc]
      have hcx' : ctr + 1 ≤ x := by
        rcases Nat.eq_or_lt_of_le hcx with h | h
        · subst h; exact absurd hp hc
        · exact h
      exact findCtrAux_some_of pred fuel (ctr + 1) x hcx' (by omega) hp
        (fun y hy hyx => hbefore y (by omega) hyx)

/-- An honest first-passing counter `x` (found from `0`) is recovered from any group base
    `b ≤ x < b + k`. -/
theorem findCtrAux_group (pred : Nat → Bool) (fuel x b k : Nat)
    (found : findCtrAux pred fuel 0 = some x) (hb : b ≤ x) (hx : x < b + k) :
    findCtrAux pred k b = some x := by
  obtain ⟨hp, -, -, hbefore⟩ := findCtrAux_spec' pred fuel 0 x found
  exact findCtrAux_some_of pred k b x hb hx hp (fun y _ hyx => hbefore y (Nat.zero_le _) hyx)

/-! ### `v3VerifyRecF` is the structured verifier on the recovered signature -/

private theorem withCtr_toNat {l : Fin 4} (ls : HtLayerSig l) (c : Nat) (hc : c < 2 ^ htCtrBits l) :
    (withCtr ls c).ctr.toNat = c := by
  simp only [withCtr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

theorem layerRec_eq (h : Hash) (t : Nat) (l : Fin 4) (ls : HtLayerSig l) (cur : Node)
    (_room : ls.ctr.toNat + kHt l ≤ 2 ^ htCtrBits l) :
    v3VerifyHtLayerRecF h t l ls cur = v3VerifyHtLayerF h t l (recLayer h t l ls cur) cur := by
  unfold v3VerifyHtLayerRecF recLayer
  cases hc : layerRecCtr h t l ls cur with
  | some c => rfl
  | none =>
    simp only [Option.getD_none]
    have fail := findCtrAux_none' (wotsPass h t l cur) (kHt l) ls.ctr.toNat hc ls.ctr.toNat
      (le_refl _) (by have := kHt_pos l; omega)
    unfold v3VerifyHtLayerF
    rw [withCtr_toNat ls _ ls.ctr.isLt]
    simp only [wotsPass] at fail
    simp [fail]

theorem v3VerifyRecF_eq (h : Hash) (msg : Message) (pk : PublicKey) (sig : Sig)
    (room : BaseOk sig) :
    v3VerifyRecF h msg pk sig = v3VerifyStructF h msg pk (recoveredSig h msg sig) := by
  obtain ⟨roomF, roomL⟩ := room
  have e : ∀ (l : Fin 4) (t : Nat) (cur : Node), v3VerifyHtLayerRecF h t l (sig.ht l) cur =
      v3VerifyHtLayerF h t l (recLayer h t l (sig.ht l) cur) cur :=
    fun l t cur => layerRec_eq h t l (sig.ht l) cur (roomL l)
  unfold v3VerifyRecF recoveredSig v3VerifyStructF
  cases hc : ftsRecCtr h msg sig with
  | none =>
    have fail := findCtrAux_none' (ftsPass h sig.rand msg) kFts sig.ctrFts.toNat hc
      sig.ctrFts.toNat (le_refl _) (by unfold kFts; omega)
    have hbase : BitVec.ofNat 26 sig.ctrFts.toNat = sig.ctrFts := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt sig.ctrFts.isLt]
    simp only [ftsPass] at fail
    simp only [Option.getD_none]
    rw [hbase, fail]
    rfl
  | some c =>
    obtain ⟨pass, -, hi, -⟩ := findCtrAux_spec' _ _ _ _ hc
    have hc26 : (BitVec.ofNat 26 c).toNat = c := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold kFts at hi roomF; omega)]
    simp only [ftsPass] at pass
    simp only [Option.getD_some]
    rw [hc26, pass]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, htOf]
    by_cases hcan : bgsCanonical (decodeHMsg (h (reqHMsg c sig.rand msg))) sig.bgs6 sig.bgs7 = true
    · simp only [hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      generalize (decodeHMsg (h (reqHMsg c sig.rand msg))).treeIdx.val = t
      generalize bgsVerifyF h (decodeHMsg (h (reqHMsg c sig.rand msg))) sig.uPath sig.bgs6 sig.bgs7 = rb
      rw [e ⟨0, by decide⟩ t rb]
      rcases v3VerifyHtLayerF h t ⟨0, by decide⟩ (recLayer h t ⟨0, by decide⟩ (sig.ht ⟨0, by decide⟩) rb) rb
        with _ | r0
      · rfl
      · simp only [Option.getD_some]
        rw [e ⟨1, by decide⟩ t r0]
        rcases v3VerifyHtLayerF h t ⟨1, by decide⟩ (recLayer h t ⟨1, by decide⟩ (sig.ht ⟨1, by decide⟩) r0) r0
          with _ | r1
        · rfl
        · simp only [Option.getD_some]
          rw [e ⟨2, by decide⟩ t r1]
          rcases v3VerifyHtLayerF h t ⟨2, by decide⟩ (recLayer h t ⟨2, by decide⟩ (sig.ht ⟨2, by decide⟩) r1) r1
            with _ | r2
          · rfl
          · simp only [Option.getD_some]
            rw [e ⟨3, by decide⟩ t r2]
            rcases v3VerifyHtLayerF h t ⟨3, by decide⟩ (recLayer h t ⟨3, by decide⟩ (sig.ht ⟨3, by decide⟩) r2) r2
              with _ | r3 <;> rfl
    · simp [hcan]

/-! ### The honest signing path, exported for the recovering verifier -/

open private v3VerifyHtLayerF_sign bgsVerifyTopClimbF_eq from ShrincsGolfCandidate.V3.LongSpec

theorem sign_layer_ctr (h : Hash) (skSeed : Node) (t : Nat) (l : Fin 4) (cur : Node)
    (ls : HtLayerSig l) (root : Node) (e : v3SignHtLayerF h skSeed t l cur = some (ls, root)) :
    findWotsCtrF h l (htLeafIdx t l) (htTreeAddr t l) cur = some ls.ctr.toNat := by
  unfold v3SignHtLayerF at e
  dsimp only [Bind.bind, Option.bind, Pure.pure] at e
  cases hfc : findWotsCtrF h l (htLeafIdx t l) (htTreeAddr t l) cur with
  | none => rw [hfc] at e; simp at e
  | some ctr =>
    rw [hfc] at e
    dsimp only at e
    injection e with hp
    rcases Prod.mk.inj hp with ⟨rfl, -⟩
    have hspec := findCtrAux_spec' _ (htGm l + 1) 0 ctr hfc
    have hctr_lt : ctr < 2 ^ htCtrBits l := by
      have hgm : htGm l + 1 < 2 ^ htCtrBits l := by fin_cases l <;> decide
      omega
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctr_lt]

/-- The honest signer's counters are first-passing searches along the verifier's own path. -/
theorem v3_sign_path (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig)
    (hs : v3SignStructF h sk msg = some sig) :
    sig.rand = saltNode (h (reqPrfMsg (skPrfOf sk) msg)) ∧
    findFtsCtrF h sig.rand msg = some sig.ctrFts.toNat ∧
    ∃ r0 r1 r2 : Node,
      let dec := decodeHMsg (h (reqHMsg sig.ctrFts.toNat sig.rand msg))
      let t := dec.treeIdx.val
      let rBgs := bgsVerifyF h dec sig.uPath sig.bgs6 sig.bgs7
      findWotsCtrF h ⟨0, by decide⟩ (htLeafIdx t ⟨0, by decide⟩) (htTreeAddr t ⟨0, by decide⟩) rBgs =
          some (sig.ht ⟨0, by decide⟩).ctr.toNat ∧
        v3VerifyHtLayerF h t ⟨0, by decide⟩ (sig.ht ⟨0, by decide⟩) rBgs = some r0 ∧
      findWotsCtrF h ⟨1, by decide⟩ (htLeafIdx t ⟨1, by decide⟩) (htTreeAddr t ⟨1, by decide⟩) r0 =
          some (sig.ht ⟨1, by decide⟩).ctr.toNat ∧
        v3VerifyHtLayerF h t ⟨1, by decide⟩ (sig.ht ⟨1, by decide⟩) r0 = some r1 ∧
      findWotsCtrF h ⟨2, by decide⟩ (htLeafIdx t ⟨2, by decide⟩) (htTreeAddr t ⟨2, by decide⟩) r1 =
          some (sig.ht ⟨2, by decide⟩).ctr.toNat ∧
        v3VerifyHtLayerF h t ⟨2, by decide⟩ (sig.ht ⟨2, by decide⟩) r1 = some r2 ∧
      findWotsCtrF h ⟨3, by decide⟩ (htLeafIdx t ⟨3, by decide⟩) (htTreeAddr t ⟨3, by decide⟩) r2 =
          some (sig.ht ⟨3, by decide⟩).ctr.toNat ∧
        v3VerifyHtLayerF h t ⟨3, by decide⟩ (sig.ht ⟨3, by decide⟩) r2 = some (unpackNode16 (v3KeygenF h sk)) := by
  unfold v3SignStructF at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  set skSeed := skSeedOf sk
  set skPrf := skPrfOf sk
  set r := saltNode (h (reqPrfMsg skPrf msg))
  cases hfc : findFtsCtrF h r msg with
  | none => rw [hfc] at hs; simp at hs
  | some ctrFts =>
    rw [hfc] at hs; dsimp only at hs
    have hfts_spec := findCtrAux_spec' _ (BGS_GM + 1) 0 ctrFts hfc
    have hfts_lt : ctrFts < 2 ^ 26 := by unfold BGS_GM at hfts_spec; omega
    set dec := decodeHMsg (h (reqHMsg ctrFts r msg))
    set tIdx := BitVec.ofNat 64 dec.treeIdx.val
    set rBgs := bgsRootF h skSeed tIdx
    cases h0 : v3SignHtLayerF h skSeed dec.treeIdx.val ⟨0, by decide⟩ rBgs with
    | none => rw [h0] at hs; simp at hs
    | some p0 =>
      rcases p0 with ⟨ls0, r0⟩
      rw [h0] at hs; dsimp only at hs
      cases h1 : v3SignHtLayerF h skSeed dec.treeIdx.val ⟨1, by decide⟩ r0 with
      | none => rw [h1] at hs; simp at hs
      | some p1 =>
        rcases p1 with ⟨ls1, r1⟩
        rw [h1] at hs; dsimp only at hs
        cases h2 : v3SignHtLayerF h skSeed dec.treeIdx.val ⟨2, by decide⟩ r1 with
        | none => rw [h2] at hs; simp at hs
        | some p2 =>
          rcases p2 with ⟨ls2, r2⟩
          rw [h2] at hs; dsimp only at hs
          cases h3 : v3SignHtLayerF h skSeed dec.treeIdx.val ⟨3, by decide⟩ r2 with
          | none => rw [h3] at hs; simp at hs
          | some p3 =>
            rcases p3 with ⟨ls3, r3⟩
            rw [h3] at hs; dsimp only at hs
            injection hs with hsig
            subst hsig
            have hctreq : (BitVec.ofNat 26 ctrFts).toNat = ctrFts := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfts_lt]
            have hbgs : bgsVerifyF h dec (bgsSignUPathF h skSeed tIdx dec.uIdx.val)
                (fun ri =>
                  let ow := if h0' : ri.val = 0 then dec.uIdx.val else (dec.leaves6 ⟨ri.val - 1, by omega⟩).val
                  bgsSignRound6F h skSeed tIdx ri ow (dec.leaves6 ri).val (dec.cws6 ri))
                (bgsSignRound5F h skSeed tIdx (dec.leaves6 ⟨6, by decide⟩).val dec.leaf7.val dec.cw7) = rBgs := by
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
            have hr3 : r3 = xmssRootF h skSeed ⟨3, by decide⟩ 0#64 := by
              unfold v3SignHtLayerF at h3
              dsimp only [Bind.bind, Option.bind, Pure.pure] at h3
              cases hfc3 : findWotsCtrF h ⟨3, by decide⟩ (htLeafIdx dec.treeIdx.val ⟨3, by decide⟩)
                  (htTreeAddr dec.treeIdx.val ⟨3, by decide⟩) r2 with
              | none => rw [hfc3] at h3; simp at h3
              | some c3 =>
                rw [hfc3] at h3; dsimp only at h3
                injection h3 with hp3
                rw [← (Prod.mk.inj hp3).2]
                congr 1
                unfold htTreeAddr layerShift htH
                have hlt37 : dec.treeIdx.val < 2 ^ 37 :=
                  lt_of_lt_of_le dec.treeIdx.isLt (by unfold HT_TOTAL_TREES; decide)
                have hdiv0 : dec.treeIdx.val / 2 ^ (28 + 9) = 0 := Nat.div_eq_of_lt hlt37
                rw [hdiv0]
            have hlay := fun (l : Fin 4) (cur : Node) (ls : HtLayerSig l) (root : Node)
                (e : v3SignHtLayerF h skSeed dec.treeIdx.val l cur = some (ls, root)) =>
              sign_layer_ctr h skSeed dec.treeIdx.val l cur ls root e
            dsimp only at hbgs
            refine ⟨rfl, ?_, r0, r1, r2, ?_⟩
            · rw [hctreq]; exact hfc
            · dsimp only
              rw [hctreq, hbgs]
              refine ⟨hlay _ _ _ _ h0, v3VerifyHtLayerF_sign h skSeed dec.treeIdx ⟨0, by decide⟩ rBgs ls0 r0 h0,
                hlay _ _ _ _ h1, v3VerifyHtLayerF_sign h skSeed dec.treeIdx ⟨1, by decide⟩ r0 ls1 r1 h1,
                hlay _ _ _ _ h2, v3VerifyHtLayerF_sign h skSeed dec.treeIdx ⟨2, by decide⟩ r1 ls2 r2 h2,
                hlay _ _ _ _ h3, ?_⟩
              rw [v3VerifyHtLayerF_sign h skSeed dec.treeIdx ⟨3, by decide⟩ r2 ls3 r3 h3, hr3, v3KeygenF,
                unpackNode16_packNode16]

/-! ### Honest recovery: the signer's counters are found again from their group bases -/

/-- Per-site raw-trial cutoffs: `ftsCap = 10 * 2^21 = 20,971,520`, `htCap l = kHt l * 82 * 8192`. -/
def ftsCap : Nat := 10 * 2097152

def htCap (l : Fin 4) : Nat := kHt l * 82 * 32768

/-- Honest range condition: `ctrFts < 10 * 2^21` and 4D HT simplex `∑ (ctr_l / (k_l * 32768)) ≤ 81`. -/
def InRange (s : Sig) : Prop := CounterWire.inSimplex (sigRaw s)

theorem inRange_fts_lt {s : Sig} (hr : InRange s) : s.ctrFts.toNat < ftsCap := hr.1

theorem inRange_ht_lt {s : Sig} (hr : InRange s) (l : Fin 4) : (s.ht l).ctr.toNat < htCap l := by
  have h2 := hr.2
  unfold sigRaw at h2
  simp only [BitVec.toNat_cast] at h2
  unfold htCap kHt
  fin_cases l
  · change (s.ht 0).ctr.toNat < 6 * 82 * 32768; omega
  · change (s.ht 1).ctr.toNat < 9 * 82 * 32768; omega
  · change (s.ht 2).ctr.toNat < 7 * 82 * 32768; omega
  · change (s.ht 3).ctr.toNat < 9 * 82 * 32768; omega

/-- Group base of a full signature: each counter rounded down to a multiple of `8`. -/
def baseSig (s : Sig) : Sig :=
  { s with
    ctrFts := BitVec.ofNat 26 (kFts * (s.ctrFts.toNat / kFts))
    ht := fun l => withCtr (s.ht l) (kHt l * ((s.ht l).ctr.toNat / kHt l)) }

theorem baseSig_rand (s : Sig) : (baseSig s).rand = s.rand := rfl
theorem baseSig_uPath (s : Sig) : (baseSig s).uPath = s.uPath := rfl
theorem baseSig_bgs6 (s : Sig) : (baseSig s).bgs6 = s.bgs6 := rfl
theorem baseSig_bgs7 (s : Sig) : (baseSig s).bgs7 = s.bgs7 := rfl
theorem baseSig_ht (s : Sig) (l : Fin 4) :
    (baseSig s).ht l = withCtr (s.ht l) (kHt l * ((s.ht l).ctr.toNat / kHt l)) := rfl

theorem htCap_le (l : Fin 4) : htCap l ≤ 2 ^ htCtrBits l := by
  fin_cases l <;> decide

theorem htCap_dvd (l : Fin 4) : kHt l ∣ htCap l := by
  fin_cases l <;> decide

private theorem group_bounds (x k cap : Nat) (hk : 0 < k) (hdvd : k ∣ cap) (hx : x < cap) :
    k * (x / k) ≤ x ∧ x < k * (x / k) + k ∧ k * (x / k) + k ≤ cap := by
  obtain ⟨m, rfl⟩ := hdvd
  have h1 := Nat.div_add_mod x k
  have h2 := Nat.mod_lt x hk
  have h3 : x / k < m := by
    rw [Nat.div_lt_iff_lt_mul hk]
    rw [Nat.mul_comm] at hx
    exact hx
  refine ⟨by omega, by omega, ?_⟩
  have : k * (x / k + 1) ≤ k * m := Nat.mul_le_mul_left k h3
  rw [Nat.mul_add, Nat.mul_one] at this
  exact this

theorem withCtr_self {l : Fin 4} (ls : HtLayerSig l) : withCtr ls ls.ctr.toNat = ls := by
  cases ls with
  | mk wots auth hi ctr =>
    simp only [withCtr, HtLayerSig.mk.injEq, true_and]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ctr.isLt]

theorem withCtr_withCtr {l : Fin 4} (ls : HtLayerSig l) (a b : Nat) :
    withCtr (withCtr ls a) b = withCtr ls b := rfl

theorem baseSig_ok (s : Sig) (hr : InRange s) : BaseOk (baseSig s) := by
  refine ⟨?_, fun l => ?_⟩
  · have g := group_bounds s.ctrFts.toNat kFts ftsCap (by decide) (by decide) (inRange_fts_lt hr)
    have hlt : kFts * (s.ctrFts.toNat / kFts) < 2 ^ 26 := by unfold ftsCap at g; omega
    change (BitVec.ofNat 26 (kFts * (s.ctrFts.toNat / kFts))).toNat + kFts ≤ 2 ^ 26
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    unfold ftsCap at g; omega
  · have g := group_bounds (s.ht l).ctr.toNat (kHt l) (htCap l) (kHt_pos l) (htCap_dvd l) (inRange_ht_lt hr l)
    have cap := htCap_le l
    change (withCtr (s.ht l) (kHt l * ((s.ht l).ctr.toNat / kHt l))).ctr.toNat + kHt l ≤ 2 ^ htCtrBits l
    rw [withCtr_toNat _ _ (by omega)]
    omega

/-- One honest layer is recovered exactly from its group base. -/
theorem recLayer_honest (h : Hash) (t : Nat) (l : Fin 4) (ls : HtLayerSig l) (cur : Node)
    (found : findWotsCtrF h l (htLeafIdx t l) (htTreeAddr t l) cur = some ls.ctr.toNat)
    (range : ls.ctr.toNat < htCap l) :
    recLayer h t l (withCtr ls (kHt l * (ls.ctr.toNat / kHt l))) cur = ls := by
  have g := group_bounds ls.ctr.toNat (kHt l) (htCap l) (kHt_pos l) (htCap_dvd l) range
  have cap := htCap_le l
  have hfound : findCtrAux (wotsPass h t l cur) (htGm l + 1) 0 = some ls.ctr.toNat := found
  unfold recLayer layerRecCtr
  rw [withCtr_toNat _ _ (by omega),
    findCtrAux_group _ _ _ _ _ hfound g.1 g.2.1]
  simp only [Option.getD_some, withCtr_withCtr, withCtr_self]

theorem htOf_eta (f : (l : Fin 4) → HtLayerSig l) :
    htOf (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) (f ⟨2, by decide⟩) (f ⟨3, by decide⟩) = f := by
  funext l
  match l with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl

/-- The recovery of the group base of an honest in-range signature is that signature. -/
theorem recovered_baseSig (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig)
    (hs : v3SignStructF h sk msg = some s) (hr : InRange s) :
    recoveredSig h msg (baseSig s) = s := by
  obtain ⟨-, hfts, r0, r1, r2, hpath⟩ := v3_sign_path h sk msg s hs
  dsimp only at hpath
  obtain ⟨p0, v0, p1, v1, p2, v2, p3, -⟩ := hpath
  have gF := group_bounds s.ctrFts.toNat kFts ftsCap (by decide) (by decide) (inRange_fts_lt hr)
  have hbF : (baseSig s).ctrFts.toNat = kFts * (s.ctrFts.toNat / kFts) := by
    change (BitVec.ofNat 26 (kFts * (s.ctrFts.toNat / kFts))).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold ftsCap at gF; omega)]
  have hcF : ftsRecCtr h msg (baseSig s) = some s.ctrFts.toNat := by
    unfold ftsRecCtr
    rw [hbF]
    exact findCtrAux_group _ _ _ _ _ hfts gF.1 gF.2.1
  have e0 := recLayer_honest h _ ⟨0, by decide⟩ (s.ht ⟨0, by decide⟩) _ p0 (inRange_ht_lt hr _)
  have e1 := recLayer_honest h _ ⟨1, by decide⟩ (s.ht ⟨1, by decide⟩) _ p1 (inRange_ht_lt hr _)
  have e2 := recLayer_honest h _ ⟨2, by decide⟩ (s.ht ⟨2, by decide⟩) _ p2 (inRange_ht_lt hr _)
  have e3 := recLayer_honest h _ ⟨3, by decide⟩ (s.ht ⟨3, by decide⟩) _ p3 (inRange_ht_lt hr _)
  unfold recoveredSig
  rw [hcF]
  simp only [Option.getD_some, baseSig_rand, baseSig_uPath, baseSig_bgs6, baseSig_bgs7, baseSig_ht]
  rw [e0, v0]
  simp only [Option.getD_some]
  rw [e1, v1]
  simp only [Option.getD_some]
  rw [e2, v2]
  simp only [Option.getD_some]
  rw [e3, htOf_eta]
  cases s
  simp only [Sig.mk.injEq, true_and]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]

/-- Completeness of the recovering verifier on honest in-range signatures. -/
theorem honest_recovers (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig)
    (hs : v3SignStructF h sk msg = some s) (hr : InRange s) :
    v3VerifyRecF h msg (v3KeygenF h sk) (baseSig s) = true := by
  rw [v3VerifyRecF_eq h msg _ _ (baseSig_ok s hr), recovered_baseSig h sk msg s hs hr]
  exact v3_correct_det h sk msg s hs

/-! ### The recovery only moves each counter inside its group -/

private theorem group_div (base c k : Nat) (hk : 0 < k) (hmod : base % k = 0) (lo : base ≤ c)
    (hi : c < base + k) : c / k = base / k := by
  obtain ⟨m, rfl⟩ : k ∣ base := Nat.dvd_of_mod_eq_zero hmod
  rw [Nat.mul_div_cancel_left m hk]
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm] at lo; exact lo
  · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; exact hi

theorem recLayer_fields (h : Hash) (t : Nat) (l : Fin 4) (ls : HtLayerSig l) (cur : Node)
    (room : ls.ctr.toNat + kHt l ≤ 2 ^ htCtrBits l) (hmod : ls.ctr.toNat % kHt l = 0) :
    (recLayer h t l ls cur).wots = ls.wots ∧ (recLayer h t l ls cur).auth = ls.auth ∧
      (recLayer h t l ls cur).hi = ls.hi ∧
      (recLayer h t l ls cur).ctr.toNat / kHt l = ls.ctr.toNat / kHt l := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  unfold recLayer
  cases hc : layerRecCtr h t l ls cur with
  | none =>
    simp only [Option.getD_none]
    rw [withCtr_toNat _ _ ls.ctr.isLt]
  | some c =>
    obtain ⟨-, lo, hi, -⟩ := findCtrAux_spec' _ _ _ _ hc
    simp only [Option.getD_some]
    rw [withCtr_toNat _ _ (by omega)]
    exact group_div _ _ _ (kHt_pos l) hmod lo hi

theorem recovered_fields (h : Hash) (msg : Message) (s : Sig) (room : BaseOk s)
    (hmodF : s.ctrFts.toNat % kFts = 0) (hmodL : ∀ l : Fin 4, (s.ht l).ctr.toNat % kHt l = 0) :
    (recoveredSig h msg s).rand = s.rand ∧ (recoveredSig h msg s).uPath = s.uPath ∧
      (recoveredSig h msg s).bgs6 = s.bgs6 ∧ (recoveredSig h msg s).bgs7 = s.bgs7 ∧
      (recoveredSig h msg s).ctrFts.toNat / kFts = s.ctrFts.toNat / kFts ∧
      ∀ l : Fin 4, ((recoveredSig h msg s).ht l).wots = (s.ht l).wots ∧
        ((recoveredSig h msg s).ht l).auth = (s.ht l).auth ∧
        ((recoveredSig h msg s).ht l).hi = (s.ht l).hi ∧
        ((recoveredSig h msg s).ht l).ctr.toNat / kHt l = (s.ht l).ctr.toNat / kHt l := by
  obtain ⟨roomF, roomL⟩ := room
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · change (BitVec.ofNat 26 ((ftsRecCtr h msg s).getD s.ctrFts.toNat)).toNat / kFts = _
    cases hc : ftsRecCtr h msg s with
    | none =>
      simp only [Option.getD_none]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt s.ctrFts.isLt]
    | some c =>
      obtain ⟨-, lo, hi, -⟩ := findCtrAux_spec' _ _ _ _ hc
      simp only [Option.getD_some]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact group_div _ _ _ (by decide) hmodF lo hi
  · intro l
    match l with
    | ⟨0, _⟩ => exact recLayer_fields h _ ⟨0, by decide⟩ _ _ (roomL _) (hmodL _)
    | ⟨1, _⟩ => exact recLayer_fields h _ ⟨1, by decide⟩ _ _ (roomL _) (hmodL _)
    | ⟨2, _⟩ => exact recLayer_fields h _ ⟨2, by decide⟩ _ _ (roomL _) (hmodL _)
    | ⟨3, _⟩ => exact recLayer_fields h _ ⟨3, by decide⟩ _ _ (roomL _) (hmodL _)

end ShrincsGolfCandidate.V3.Spec
