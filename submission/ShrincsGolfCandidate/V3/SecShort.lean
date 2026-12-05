import ShrincsGolfCandidate.V3.SecFinalTransfer
import ShrincsGolfCandidate.V3.ShortWire

/-!
# The recovering verifier as an oracle computation (`S = 2,932 B`)

`verifyRecOracle msg pk s` tries the group candidates of every grinding site, in order, and
reuses the passing candidate's answer (no repeated query). It evaluates to `v3VerifyRecF` and,
on every accepted run, makes exactly `verifyRecCallsF` calls.
-/

namespace ShrincsGolfCandidate.V3.SecFinalTransfer

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Requests Spec Digits BgsCode Extraction SecCodec

set_option maxHeartbeats 800000

/-- Try candidates `c, c + 1, …` (at most `k`); return the first passing counter and its answer. -/
def candOracle {β : Type} (ask : Nat → OracleComp HashSpec β) (accept : β → Bool) :
    Nat → Nat → OracleComp HashSpec (Option (Nat × β))
  | 0, _ => pure none
  | k + 1, c => do
    let a ← ask c
    if accept a then pure (some (c, a)) else candOracle ask accept k (c + 1)

theorem eval_candOracle {β : Type} (h : Hash) (ask : Nat → OracleComp HashSpec β) (accept : β → Bool)
    (k c : Nat) :
    evalWithAnswerFn h (candOracle ask accept k c) =
      (findCtrAux (fun i => accept (evalWithAnswerFn h (ask i))) k c).map
        (fun i => (i, evalWithAnswerFn h (ask i))) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    simp only [candOracle, findCtrAux, evalWithAnswerFn_bind]
    by_cases hp : accept (evalWithAnswerFn h (ask c)) = true
    · simp [hp, evalWithAnswerFn_pure]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      exact ih (c + 1)

theorem hashCalls_candOracle {β : Type} (h : Hash) (ask : Nat → OracleComp HashSpec β)
    (accept : β → Bool) (one : ∀ i, hashCalls h (ask i) = 1) (k c x : Nat)
    (found : findCtrAux (fun i => accept (evalWithAnswerFn h (ask i))) k c = some x) :
    hashCalls h (candOracle ask accept k c) = x - c + 1 := by
  induction k generalizing c with
  | zero => simp [findCtrAux] at found
  | succ k ih =>
    simp only [candOracle, hashCalls_bind, one]
    simp only [findCtrAux] at found
    by_cases hp : accept (evalWithAnswerFn h (ask c)) = true
    · simp only [hp, ↓reduceIte, Option.some.injEq] at found
      subst found
      simp [hp, hashCalls_pure]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at found ⊢
      have := findCtrAux_spec' _ _ _ _ found
      rw [ih (c + 1) found]
      omega

/-- Everything after the WOTS digest query of `htLayerOracle`. -/
def layerTail (t : Nat) (l : Fin 4) (s : HtLayerSig l) (ans : BitVec 256) : OracleComp HashSpec (Option Node) :=
  let lf := htLeafIdx t l
  let tree := htTreeAddr t l
  if !wotsAnswer l ans then pure none
  else
    let lo := wotsLoMask (ans.extractLsb' 0 64)
    let hi := ans.extractLsb' 64 64
    if !(decide (s.hi.toNat < 2 ^ wideTotal (wotsSlotWide l lo hi))) then pure none
    else do
      let ends ← gather (htL l) fun c =>
        let st := extractDigit l lo hi c
        chainOracle (chainRequest (w0WotsStep l.val lf c.val) tree) (wotsSig129 l lo hi s c) st
          (htW l - 1 - st)
      let leaf ← queryNodeHash (reqWotsCompress (htL l) (htL_le_22 l) l.val lf tree ends)
      xmssOracle l tree lf leaf s.auth (htH l)

theorem htLayerOracle_eq (t : Nat) (l : Fin 4) (s : HtLayerSig l) (cur : Node) :
    htLayerOracle t l s cur =
      queryH (reqWotsDigest l.val (htLeafIdx t l) s.ctr.toNat (htTreeAddr t l) cur) >>=
        layerTail t l s := rfl

theorem layerTail_withCtr (t : Nat) (l : Fin 4) (s : HtLayerSig l) (c : Nat) (ans : BitVec 256) :
    layerTail t l (withCtr s c) ans = layerTail t l s ans := rfl

/-- The layer check with counter recovery. -/
def layerRecOracle (t : Nat) (l : Fin 4) (s : HtLayerSig l) (cur : Node) :
    OracleComp HashSpec (Option Node) := do
  let found ← candOracle (fun c => queryH (reqWotsDigest l.val (htLeafIdx t l) c (htTreeAddr t l) cur))
    (wotsAnswer l) (kHt l) s.ctr.toNat
  match found with
  | none => pure none
  | some (_, ans) => layerTail t l s ans

def htRecOracle (t : Nat) (s : Sig) : List (Fin 4) → Node → OracleComp HashSpec (Option Node)
  | [], cur => pure (some cur)
  | l :: ls, cur => do
    let some r ← layerRecOracle t l (s.ht l) cur | return none
    htRecOracle t s ls r

/-- The recovering verifier with every candidate call. -/
def verifyRecOracle (msg : Message) (pk : PublicKey) (s : Sig) : OracleComp HashSpec Bool := do
  let found ← candOracle (fun c => queryH (reqHMsg c s.rand msg)) hmsgAccept kFts s.ctrFts.toNat
  match found with
  | none => pure false
  | some (_, ans) =>
    let d := decodeHMsg ans
    if !bgsCanonical d s.bgs6 s.bgs7 then pure false
    else
      let b ← bgsOracle d s.uPath s.bgs6 s.bgs7
      acceptRoot pk <$> htRecOracle d.treeIdx.val s
        [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] b

/-! ### Evaluation -/

private theorem eval_queryH' (h : Hash) (q : Query) : evalWithAnswerFn h (queryH q) = h q := rfl

theorem layerRecCtr_eq (h : Hash) (t : Nat) (l : Fin 4) (s : HtLayerSig l) (cur : Node) :
    findCtrAux (fun i => wotsAnswer l
        (evalWithAnswerFn h (queryH (reqWotsDigest l.val (htLeafIdx t l) i (htTreeAddr t l) cur))))
        (kHt l) s.ctr.toNat = layerRecCtr h t l s cur := rfl

theorem eval_layerTail (h : Hash) (t : Nat) (l : Fin 4) (s : HtLayerSig l) (cur : Node) (c : Nat)
    (hc : c < 2 ^ htCtrBits l) :
    evalWithAnswerFn h (layerTail t l s
        (h (reqWotsDigest l.val (htLeafIdx t l) c (htTreeAddr t l) cur))) =
      v3VerifyHtLayerF h t l (withCtr s c) cur := by
  rw [← eval_htLayerOracle, htLayerOracle_eq, evalWithAnswerFn_bind, eval_queryH',
    layerTail_withCtr]
  have : (withCtr s c).ctr.toNat = c := by
    simp only [withCtr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  rw [this]

theorem eval_layerRecOracle (h : Hash) (t : Nat) (l : Fin 4) (s : HtLayerSig l) (cur : Node)
    (room : s.ctr.toNat + kHt l ≤ 2 ^ htCtrBits l) :
    evalWithAnswerFn h (layerRecOracle t l s cur) = v3VerifyHtLayerRecF h t l s cur := by
  unfold layerRecOracle v3VerifyHtLayerRecF
  rw [evalWithAnswerFn_bind, eval_candOracle, layerRecCtr_eq]
  cases hc : layerRecCtr h t l s cur with
  | none => rfl
  | some c =>
    obtain ⟨-, -, hi, -⟩ := findCtrAux_spec' _ _ _ _ hc
    exact eval_layerTail h t l s cur c (by omega)

def htRecVerify (h : Hash) (t : Nat) (s : Sig) : List (Fin 4) → Node → Option Node
  | [], cur => some cur
  | l :: ls, cur => (v3VerifyHtLayerRecF h t l (s.ht l) cur).bind (htRecVerify h t s ls)

theorem eval_htRecOracle (h : Hash) (t : Nat) (s : Sig) (room : BaseOk s) (layers : List (Fin 4))
    (cur : Node) :
    evalWithAnswerFn h (htRecOracle t s layers cur) = htRecVerify h t s layers cur := by
  induction layers generalizing cur with
  | nil => rfl
  | cons l ls ih =>
    rw [htRecOracle, evalWithAnswerFn_bind, eval_layerRecOracle h t l _ cur (room.2 l), htRecVerify]
    cases v3VerifyHtLayerRecF h t l (s.ht l) cur with
    | none => rfl
    | some r => exact ih r

theorem eval_verifyRecOracle (h : Hash) (msg : Message) (pk : PublicKey) (s : Sig) (room : BaseOk s) :
    evalWithAnswerFn h (verifyRecOracle msg pk s) = v3VerifyRecF h msg pk s := by
  unfold verifyRecOracle v3VerifyRecF
  rw [evalWithAnswerFn_bind, eval_candOracle]
  have hf : findCtrAux (fun i => hmsgAccept (evalWithAnswerFn h (queryH (reqHMsg i s.rand msg))))
      kFts s.ctrFts.toNat = ftsRecCtr h msg s := rfl
  rw [hf]
  cases hc : ftsRecCtr h msg s with
  | none => rfl
  | some c =>
    simp only [Option.map_some, eval_queryH']
    by_cases hcan : (!bgsCanonical (decodeHMsg (h (reqHMsg c s.rand msg))) s.bgs6 s.bgs7) = true
    · rw [if_pos hcan, if_pos hcan]; rfl
    · rw [if_neg hcan, if_neg hcan]
      rw [evalWithAnswerFn_bind, eval_bgsOracle, evalWithAnswerFn_map, eval_htRecOracle h _ s room]
      simp only [htRecVerify, acceptRoot]
      rcases v3VerifyHtLayerRecF h _ ⟨0, by decide⟩ (s.ht ⟨0, by decide⟩) _ with _ | r0
      · rfl
      · simp only [Option.bind_some]
        rcases v3VerifyHtLayerRecF h _ ⟨1, by decide⟩ (s.ht ⟨1, by decide⟩) r0 with _ | r1
        · rfl
        · simp only [Option.bind_some]
          rcases v3VerifyHtLayerRecF h _ ⟨2, by decide⟩ (s.ht ⟨2, by decide⟩) r1 with _ | r2
          · rfl
          · simp only [Option.bind_some]
            rcases v3VerifyHtLayerRecF h _ ⟨3, by decide⟩ (s.ht ⟨3, by decide⟩) r2 with _ | r3
            · rfl
            · rfl

/-! ### Calls on accepted runs -/

open private layerCost from ShrincsGolfCandidate.V3.SecFinalTransfer

private theorem hashCalls_queryH' (h : Hash) (q : Query) : hashCalls h (queryH q) = 1 := rfl

private theorem hashCalls_map' {α β : Type} (h : Hash) (p : OracleComp HashSpec α) (f : α → β) :
    hashCalls h (f <$> p) = hashCalls h p := by
  rw [map_eq_pure_bind, hashCalls_bind]
  simp only [hashCalls_pure, Nat.add_zero]

private theorem layerCost_pos (t : Nat) (l : Fin 4) : 1 ≤ layerCost t l := by
  unfold layerCost; omega

theorem layerRec_some (h : Hash) (t : Nat) (l : Fin 4) (ls : HtLayerSig l) (cur r : Node)
    (e : v3VerifyHtLayerRecF h t l ls cur = some r) :
    ∃ c, layerRecCtr h t l ls cur = some c ∧ v3VerifyHtLayerF h t l (withCtr ls c) cur = some r := by
  unfold v3VerifyHtLayerRecF at e
  cases hc : layerRecCtr h t l ls cur with
  | none => rw [hc] at e; cases e
  | some c => rw [hc] at e; exact ⟨c, rfl, e⟩

theorem hashCalls_layerRecOracle_of_some (h : Hash) (t : Fin HT_TOTAL_TREES) (l : Fin 4)
    (s : HtLayerSig l) (cur : Node) (room : s.ctr.toNat + kHt l ≤ 2 ^ htCtrBits l) (c : Nat)
    (hc : layerRecCtr h t.val l s cur = some c) (root : Node)
    (ok : v3VerifyHtLayerF h t.val l (withCtr s c) cur = some root) :
    hashCalls h (layerRecOracle t.val l s cur) = (c - s.ctr.toNat) + layerCost t.val l := by
  obtain ⟨-, lo, hi, -⟩ := findCtrAux_spec' _ _ _ _ hc
  have hc' : (withCtr s c).ctr.toNat = c := by
    simp only [withCtr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ htCtrBits l by omega)]
  have full := hashCalls_htLayerOracle_of_some h t l (withCtr s c) cur root ok
  rw [htLayerOracle_eq, hashCalls_bind, hashCalls_queryH', eval_queryH',
    layerTail_withCtr, hc'] at full
  have pos := layerCost_pos t.val l
  unfold layerRecOracle
  rw [hashCalls_bind, hashCalls_candOracle h _ _ (fun i => hashCalls_queryH' h _) _ _ c
    ((layerRecCtr_eq h t.val l s cur).trans hc), eval_candOracle, layerRecCtr_eq, hc]
  simp only [Option.map_some, eval_queryH']
  omega

theorem hashCalls_verifyRecOracle_of_accept (h : Hash) (msg : Message) (pk : PublicKey) (s : Sig)
    (room : BaseOk s) (ok : v3VerifyRecF h msg pk s = true) :
    hashCalls h (verifyRecOracle msg pk s) = verifyRecCallsF h msg s := by
  unfold v3VerifyRecF at ok
  unfold verifyRecOracle verifyRecCallsF
  have hf : findCtrAux (fun i => hmsgAccept (evalWithAnswerFn h (queryH (reqHMsg i s.rand msg))))
      kFts s.ctrFts.toNat = ftsRecCtr h msg s := rfl
  rw [hashCalls_bind, eval_candOracle, hf]
  cases hc : ftsRecCtr h msg s with
  | none => rw [hc] at ok; cases ok
  | some c =>
    rw [hc] at ok
    rw [hashCalls_candOracle h _ _ (fun i => hashCalls_queryH' h _) _ _ c (hf.trans hc)]
    simp only [Option.map_some, eval_queryH']
    simp only at ok
    set d := decodeHMsg (h (reqHMsg c s.rand msg)) with hd
    by_cases hcan : (!bgsCanonical d s.bgs6 s.bgs7) = true
    · rw [if_pos hcan] at ok; cases ok
    rw [if_neg hcan] at ok
    rw [if_neg hcan, if_neg hcan]
    rw [hashCalls_bind, hashCalls_bgsOracle, eval_bgsOracle, hashCalls_map']
    set t := d.treeIdx with ht
    set rb := bgsVerifyF h d s.uPath s.bgs6 s.bgs7 with hrb
    have layer (l : Fin 4) (cur : Node) (c' : Nat) (hc' : layerRecCtr h t.val l (s.ht l) cur = some c')
        (root : Node) (ok' : v3VerifyHtLayerF h t.val l (withCtr (s.ht l) c') cur = some root) :=
      hashCalls_layerRecOracle_of_some h t l (s.ht l) cur (room.2 l) c' hc' root ok'
    have evalLayer (l : Fin 4) (cur : Node) :=
      eval_layerRecOracle h t.val l (s.ht l) cur (room.2 l)
    rcases e0 : v3VerifyHtLayerRecF h t.val ⟨0, by decide⟩ (s.ht ⟨0, by decide⟩) rb with _ | r0
    · rw [e0] at ok; cases ok
    rw [e0] at ok
    simp only at ok
    obtain ⟨c0, h0, v0⟩ := layerRec_some _ _ _ _ _ _ e0
    rcases e1 : v3VerifyHtLayerRecF h t.val ⟨1, by decide⟩ (s.ht ⟨1, by decide⟩) r0 with _ | r1
    · rw [e1] at ok; cases ok
    rw [e1] at ok
    simp only at ok
    obtain ⟨c1, h1, v1⟩ := layerRec_some _ _ _ _ _ _ e1
    rcases e2 : v3VerifyHtLayerRecF h t.val ⟨2, by decide⟩ (s.ht ⟨2, by decide⟩) r1 with _ | r2
    · rw [e2] at ok; cases ok
    rw [e2] at ok
    simp only at ok
    obtain ⟨c2, h2, v2⟩ := layerRec_some _ _ _ _ _ _ e2
    rcases e3 : v3VerifyHtLayerRecF h t.val ⟨3, by decide⟩ (s.ht ⟨3, by decide⟩) r2 with _ | r3
    · rw [e3] at ok; cases ok
    obtain ⟨c3, h3, v3⟩ := layerRec_some _ _ _ _ _ _ e3
    rw [h0]; simp only; rw [v0]; simp only
    rw [h1]; simp only; rw [v1]; simp only
    rw [h2]; simp only; rw [v2]; simp only
    rw [h3]; simp only; rw [v3]; simp only
    simp only [htRecOracle, hashCalls_bind, evalLayer, e0, e1, e2,
      layer ⟨0, by decide⟩ rb c0 h0 r0 v0, layer ⟨1, by decide⟩ r0 c1 h1 r1 v1,
      layer ⟨2, by decide⟩ r1 c2 h2 r2 v2, layer ⟨3, by decide⟩ r2 c3 h3 r3 v3, hashCalls_pure]
    simp only [evalLayer, e3, hashCalls_pure]
    obtain ⟨-, lF, -, -⟩ := findCtrAux_spec' _ _ _ _ hc
    have h0eq : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
    have h1eq : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
    have h2eq : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
    have h3eq : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
    simp [h0eq, h1eq, h2eq, h3eq, layerCost, htL, htLLo, htLHi, htW, htTargetSum, htH] at *
    omega

end ShrincsGolfCandidate.V3.SecFinalTransfer
