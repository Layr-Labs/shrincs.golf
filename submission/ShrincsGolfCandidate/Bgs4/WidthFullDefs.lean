import ShrincsGolfCandidate.Bgs4.WidthPeel
import ShrincsGolfCandidate.Bgs4.WidthWotsPatch

/-! Addressed finite-table reprogramming for the variable-width BGS circuit.
The proof is adapted from the five-layer argument in competition entry #167.
Every stored circuit answer is raw and uniformly distributed on 256 bits. -/
namespace ShrincsGolfCandidate.Bgs4.WidthFull
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Wire Codebook Scheme Security Security.FiniteTable Security.Circuit Security.BlindGame
open scoped BigOperators ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000
noncomputable def addressedTable {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots) (q : Query) : BitVec 256 := by
  classical
  exact
    match prfMsgFrame (skPrfOf ω.sk) q with
    | some msg => combinePrfAns (ω.rLo msg) (ω.rHi msg)
    | none =>
      match hMsgFrame q with
      | some (c, r, msg) =>
          if h : r = ω.rLo msg ∧ inSearchPrefix decodeHMsg mFts (ω.ftsRaw msg) c then
            ω.ftsRaw msg ⟨c, h.2.1⟩
          else base q
      | none =>
        match wotsFrame q with
        | some (w, c, nd) =>
            if h : nd = ω.v.nv (honestMsgSite w) ∧
                inSearchPrefix (WidthBook.decode w.l.val) (htSearchCap mWots w.l.val)
                  (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c then
              ω.wotsRaw w ⟨c, lt_of_lt_of_le h.2.1 (htSearchCap_le mWots w.l.val)⟩
            else base q
        | none =>
          WidthAction.overlay base (skSeedOf ω.sk) ω.v q

theorem addressedTable_of_queryTag_lt_two {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    {q : Query} (ht : queryTag q < 2) :
    addressedTable base ω q = WidthAction.overlay base (skSeedOf ω.sk) ω.v q := by
  have h2 : prfMsgFrame (skPrfOf ω.sk) q = none := by
    cases h : prfMsgFrame (skPrfOf ω.sk) q with
    | none => rfl
    | some m => have := (queryTag_of_prfMsgFrame h).1; simp [TAG_PRF_MSG] at this; omega
  have h3 : hMsgFrame q = none := by
    cases h : hMsgFrame q with
    | none => rfl
    | some r => have := queryTag_of_hMsgFrame h; simp [TAG_H_MSG] at this; omega
  have h4 : wotsFrame q = none := by
    cases h : wotsFrame q with
    | none => rfl
    | some r => have := queryTag_of_wotsFrame h; simp [TAG_H_WOTS] at this; omega
  unfold addressedTable; rw [h2, h3, h4]
theorem addressedTable_of_prfMsgFrame {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    {q : Query} {msg : Message} (h : prfMsgFrame (skPrfOf ω.sk) q = some msg) :
    addressedTable base ω q = combinePrfAns (ω.rLo msg) (ω.rHi msg) := by
  unfold addressedTable; rw [h]

theorem addressedTable_of_hMsgFrame {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    {q : Query} {c : Nat} {r : BitVec 128} {msg : Message} (h : hMsgFrame q = some (c, r, msg)) :
    addressedTable base ω q =
      letI := Classical.propDecidable
      if hc : r = ω.rLo msg ∧ inSearchPrefix decodeHMsg mFts (ω.ftsRaw msg) c then
        ω.ftsRaw msg ⟨c, hc.2.1⟩
      else base q := by
  have htag : queryTag q = TAG_H_MSG := queryTag_of_hMsgFrame h
  have h2 : prfMsgFrame (skPrfOf ω.sk) q = none := by
    cases hp : prfMsgFrame (skPrfOf ω.sk) q with
    | none => rfl
    | some m => have := (queryTag_of_prfMsgFrame hp).1; rw [htag] at this; simp [TAG_H_MSG, TAG_PRF_MSG] at this
  unfold addressedTable; rw [h2, h]; dsimp only
  by_cases hc : r = ω.rLo msg ∧ inSearchPrefix decodeHMsg mFts (ω.ftsRaw msg) c
  · rw [dif_pos hc, dif_pos hc]
  · rw [dif_neg hc, dif_neg hc]

theorem addressedTable_of_wotsFrame {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    {q : Query} {w : WotsLeaf} {c : Nat} {nd : Node} (h : wotsFrame q = some (w, c, nd)) :
    addressedTable base ω q =
      letI := Classical.propDecidable
      if hc : nd = ω.v.nv (honestMsgSite w) ∧
          inSearchPrefix (WidthBook.decode w.l.val) (htSearchCap mWots w.l.val)
            (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c then
        ω.wotsRaw w ⟨c, lt_of_lt_of_le hc.2.1 (htSearchCap_le mWots w.l.val)⟩
      else base q := by
  have htag : queryTag q = TAG_H_WOTS := queryTag_of_wotsFrame h
  have h2 : prfMsgFrame (skPrfOf ω.sk) q = none := by
    cases hp : prfMsgFrame (skPrfOf ω.sk) q with
    | none => rfl
    | some m => have := (queryTag_of_prfMsgFrame hp).1; rw [htag] at this; simp [TAG_H_WOTS, TAG_PRF_MSG] at this
  have h3 : hMsgFrame q = none := by
    cases hm : hMsgFrame q with
    | none => rfl
    | some r => have := queryTag_of_hMsgFrame hm; rw [htag] at this; simp [TAG_H_WOTS, TAG_H_MSG] at this
  unfold addressedTable; rw [h2, h3, h]; dsimp only
  by_cases hc : nd = ω.v.nv (honestMsgSite w) ∧
      inSearchPrefix (WidthBook.decode w.l.val) (htSearchCap mWots w.l.val)
        (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c
  · rw [dif_pos hc, dif_pos hc]
  · rw [dif_neg hc, dif_neg hc]

theorem addressedTable_wirePrfMsg {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (msg : Message) :
    addressedTable base ω (wirePrfMsg (skPrfOf ω.sk) msg) = combinePrfAns (ω.rLo msg) (ω.rHi msg) :=
  addressedTable_of_prfMsgFrame base ω (prfMsgFrame_wirePrfMsg (skPrfOf ω.sk) msg)

theorem addressedTable_wireHMsg {mFts mWots : Nat} (hmFts : mFts < 2 ^ 32)
    (base : Hash) (ω : FullSecrets mFts mWots) (msg : Message) (c : Fin mFts)
    (hc : inSearchPrefix decodeHMsg mFts (ω.ftsRaw msg) c.val) :
    addressedTable base ω (wireHMsg c.val (ω.rLo msg) msg) = ω.ftsRaw msg c := by
  have hc32 : c.val < 2 ^ 32 := lt_trans c.isLt hmFts
  have hf : hMsgFrame (wireHMsg c.val (ω.rLo msg) msg) = some (c.val, ω.rLo msg, msg) := by
    rw [hMsgFrame_wireHMsg, Nat.mod_eq_of_lt hc32]
  rw [addressedTable_of_hMsgFrame base ω hf, dif_pos ⟨rfl, hc⟩]

theorem addressedTable_wireHWots {mFts mWots : Nat} (hmWots : mWots ≤ 2 ^ 24)
    (base : Hash) (ω : FullSecrets mFts mWots) (w : WotsLeaf)
    (c : Fin (htSearchCap mWots w.l.val))
    (hc : inSearchPrefix (WidthBook.decode w.l.val) (htSearchCap mWots w.l.val)
      (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c.val) :
    addressedTable base ω (wireHWots w.l.val w.tree.val w.leaf.val c.val (ω.v.nv (honestMsgSite w))) =
      ω.wotsRaw w ⟨c.val, lt_of_lt_of_le c.isLt (htSearchCap_le mWots w.l.val)⟩ := by
  have hc24 : c.val < 2 ^ 24 := lt_of_lt_of_le (lt_of_lt_of_le c.isLt (htSearchCap_le mWots w.l.val)) hmWots
  have hf : wotsFrame (wireHWots w.l.val w.tree.val w.leaf.val c.val (ω.v.nv (honestMsgSite w))) =
      some (w, c.val, ω.v.nv (honestMsgSite w)) := by
    rw [wotsFrame_wireHWots w, Nat.mod_eq_of_lt hc24]
  rw [addressedTable_of_wotsFrame base ω hf, dif_pos ⟨rfl, hc⟩]

/-! #### 4c (cont.). Five-Layer Peeling Proof of `addressedTable_law` -/

end ShrincsGolfCandidate.Bgs4.WidthFull
