import ShrincsGolfCandidate.Bgs4.Ext2899.BlindProjHTape2899

/-!
# EXT-15C-H · `BlindProjHSim2899.lean`: support lemmas for the lock-step of the detached game with the eager R97 run

* `recordBadDet` on an `H_msg` query only appends to `tag3` (first time); on any other query it leaves `sd`, `sigPt`,
  `log`, `tag3` alone and adds the query to `seenCase2` the first time.
* `honestH` is never read (`recordBadDet_honestH`, `signFromFound_honestH`).
* `ewalk_prSearch`: the plain signer's line search on the eager table is R97's eager walk.
* `final_bad_imp`: the detached `H_msg` failure implies R97's `detBadH` under the coupling invariant.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899.ProjH

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.CarryCodebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BB2899
open ShrincsGolfCandidate.Bgs4.Ext2899.ProjHGen
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm Core advSeen isHonestSig)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97.Eager
open ShrincsGolfCandidate.Bgs4.Ext2899.R97.Refined (detBadH)
open scoped ENNReal

set_option maxHeartbeats 1000000
set_option maxRecDepth 65536
set_option linter.constructorNameAsVariable false
attribute [local irreducible] footprint tableDraw extend
attribute [local irreducible] keygenIdeal signIdeal verifyIdeal M_FTS M_WOTS

/-! ### 1. `recordBadDet` -/

theorem recordBadDet_hmsg (ω : Sec) (st : DetState) {q : Query} {r : RVal} {m : Message}
    (hq : hMsgFrame q = some (r, m)) (y : BitVec 256) :
    recordBadDet ω st q y =
      if q ∈ st.seenCase2 then st else { st with seenCase2 := q :: st.seenCase2, tag3 := (r, m, y) :: st.tag3 } := by
  classical
  have htag := queryTag_of_hMsgFrame hq
  have h1 : queryTag q ≠ TAG_PRF := by rw [htag]; decide
  have h2 : queryTag q ≠ TAG_PRF_MSG := by rw [htag]; decide
  unfold recordBadDet
  by_cases hs : q ∈ st.seenCase2
  · simp only [hs, if_true]
  · simp only [hs, if_false, frame_none_of_hMsgFrame' hq, h1, h2, hq]

theorem recordBadDet_nonH (ω : Sec) (st : DetState) {q : Query} (hq : hMsgFrame q = none) (y : BitVec 256) :
    (recordBadDet ω st q y).sd = st.sd ∧ (recordBadDet ω st q y).sigPt = st.sigPt ∧
      (recordBadDet ω st q y).log = st.log ∧ (recordBadDet ω st q y).tag3 = st.tag3 ∧
      (recordBadDet ω st q y).seenCase2 = (if q ∈ st.seenCase2 then st.seenCase2 else q :: st.seenCase2) ∧
      (recordBadDet ω st q y).l3Mod = st.l3Mod := by
  classical
  unfold recordBadDet
  by_cases hs : q ∈ st.seenCase2
  · simp [hs]
  · simp only [hs, if_false]
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · split_ifs
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [hq]; dsimp only
        split
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem recordBadDet_honestH (ω : Sec) (st : DetState) (q : Query) (y : BitVec 256) (h : List Query) :
    recordBadDet ω { st with honestH := h } q y = { recordBadDet ω st q y with honestH := h } := by
  classical
  unfold recordBadDet
  by_cases hs : q ∈ st.seenCase2
  · simp only [hs, if_true]
  · simp only [hs, if_false]
    split
    · rfl
    · split_ifs
      · rfl
      · rfl
      · split
        · rfl
        · split <;> rfl

theorem signFromFound_honestH (ω : Sec) (st : DetState) (msg : Message) (f : Option (Nat × GoodDigest))
    (o : Option (Bytes S_BYTES)) (h : List Query) :
    signFromFound ω { st with honestH := h } msg f o =
      ((signFromFound ω st msg f o).1, { (signFromFound ω st msg f o).2 with honestH := h }) := by
  unfold signFromFound
  rcases o with _ | sig
  · rfl
  · rcases f with _ | ⟨j, gd⟩
    · rfl
    · dsimp only; split <;> rfl

/-! ### 2. Secrets other than `prfMsg`, and the signature point -/

def ansOf (R : RVal) : BitVec 256 := R.setWidth 256

theorem rOfAns_ansOf (R : RVal) : rOfAns (ansOf R) = R := by
  unfold rOfAns ansOf
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  have h1 : decide (i < 97) = true := decide_eq_true hi
  have h2 : decide (i < 256) = true := decide_eq_true (by omega)
  rw [h1, h2]; rfl

theorem rAt_zero (R : RVal) : rAt R 0 = R := by simp [rAt]

/-- The secrets of `e` with every `PRF_msg` answer set so that trial `0` is `R`. -/
def secAt (e : Sec) (R : RVal) : Sec := { e with prfMsg := fun _ => ansOf R }

theorem secAt_R (e : Sec) (R : RVal) (msg : Message) : rAt (rOfAns ((secAt e R).prfMsg msg)) 0 = R := by
  simp [secAt, rOfAns_ansOf, rAt_zero]

/-- `plantedSig` through its two secret inputs. -/
noncomputable def psf (pw : Fin D_LAYERS → Fin (2 ^ H_TOTAL) → Option (Nat × WotsDigits)) (v : CircuitVals)
    (R : RVal) (gd : GoodDigest) : Option (Bytes S_BYTES) :=
  let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  match pw ⟨0, by decide⟩ pos, pw ⟨1, by decide⟩ pos, pw ⟨2, by decide⟩ pos, pw ⟨3, by decide⟩ pos with
  | some (c0, cw0), some (c1, cw1), some (c2, cw2), some (c3, cw3) =>
      some (encodeSig (carryCompress (canonicalParsedSig v gd ![cw0, cw1, cw2, cw3] R ![c0, c1, c2, c3])))
  | _, _, _, _ => none

theorem plantedSig_eq_psf (ω : Sec) (msg : Message) (j : Nat) (gd : GoodDigest) :
    plantedSig ω msg j gd = psf (plantedWots ω) ω.v (rAt (rOfAns (ω.prfMsg msg)) j) gd := rfl

/-- The accepted branch of `signFromFound` through its secret inputs. -/
noncomputable def sff (pw : Fin D_LAYERS → Fin (2 ^ H_TOTAL) → Option (Nat × WotsDigits)) (R : RVal)
    (st : DetState) (msg : Message) (gd : GoodDigest) (o : Option (Bytes S_BYTES)) :
    Option (Bytes S_BYTES) × DetState :=
  match o with
  | none => (none, { st with log := st.log ++ [⟨msg, none⟩] })
  | some sig =>
    let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
    match pw ⟨0, by decide⟩ pos, pw ⟨1, by decide⟩ pos, pw ⟨2, by decide⟩ pos, pw ⟨3, by decide⟩ pos with
    | some (c0, cw0), some (c1, cw1), some (c2, cw2), some (c3, cw3) =>
        (some sig, { st with
          sd := gd :: st.sd
          sw := updateSw4 st.sw pos ![c0, c1, c2, c3] ![cw0, cw1, cw2, cw3]
          sigPt := Function.update st.sigPt msg (some R)
          log := st.log ++ [⟨msg, some sig⟩] })
    | _, _, _, _ => (some sig, { st with log := st.log ++ [⟨msg, some sig⟩], badNow := true })

theorem signFromFound_eq_sff (ω : Sec) (st : DetState) (msg : Message) (j : Nat) (gd : GoodDigest)
    (o : Option (Bytes S_BYTES)) :
    signFromFound ω st msg (some (j, gd)) o = sff (plantedWots ω) (rAt (rOfAns (ω.prfMsg msg)) j) st msg gd o := by
  cases o <;> rfl

theorem plantedWots_congr {ω1 ω2 : Sec} (hw : ω1.wotsRaw = ω2.wotsRaw) : plantedWots ω1 = plantedWots ω2 := by
  funext l pos; unfold plantedWots; rw [hw]

theorem accOK_pos (ω : Sec) {g1 g2 : GoodDigest} (h : g1.pos = g2.pos) : accOK ω g1 = accOK ω g2 := by
  unfold accOK; simp only [h]

theorem covGT_samePos {sd : List GoodDigest} {gd : GoodDigest} (h : covGT sd gd) : ∃ p ∈ sd, p.pos = gd.pos := by
  rcases (h ⟨0, by decide⟩).1 with ⟨p, hp, hpos, _⟩ | ⟨_, _, p, hp, hpos, _⟩
  · exact ⟨p, hp, hpos⟩
  · exact ⟨p, hp, hpos⟩

/-! ### 3. The line search is R97's eager walk -/

theorem decFam_eq (ω : Sec) (a : BitVec 256) :
    decFam ω a = match decodeHMsgFor (l3Auth1ModV ω.v) a with
      | none => none
      | some gd => if accOK ω gd = true then some gd else none := rfl

theorem eval_prSearch_succ (ω : Sec) (H : Hash) (msg : Message) (n i : Nat) :
    evalWithAnswerFn H (prSearch ω msg (n + 1) i) =
      match decFam ω (H (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) with
      | some gd => some (i, gd)
      | none => evalWithAnswerFn H (prSearch ω msg n (i + 1)) := by
  rw [prSearch_succ, decFam_eq]
  show evalWithAnswerFn H (match decodeHMsgFor (l3Auth1ModV ω.v) (H (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) with
    | none => prSearch ω msg n (i + 1)
    | some gd => if (plantedSig ω msg i gd).isSome then pure (some (i, gd)) else prSearch ω msg n (i + 1)) = _
  cases decodeHMsgFor (l3Auth1ModV ω.v) (H (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) with
  | none => rfl
  | some gd =>
    dsimp only
    rw [plantedSig_isSome_eq]
    cases accOK ω gd <;> simp

theorem ewalk_prSearch (ω : Sec) (H : Hash) (T : G97 × Message → Option GoodDigest)
    (hT : ∀ r m, T (ofR r, m) = decFam ω (H (wireHMsg r m))) (msg : Message) :
    ∀ (n i : Nat) (κ : G97 × Message → Option (Option GoodDigest)), (∀ z, κ (z, msg) ≠ none → T (z, msg) = none) →
      (ewalk (Pfam ω) msg (ofR (rOfAns (ω.prfMsg msg))) T n i κ).1 =
          (evalWithAnswerFn H (prSearch ω msg n i)).map (fun p => lineG (ofR (rOfAns (ω.prfMsg msg))) p.1) ∧
        ∀ j gd, evalWithAnswerFn H (prSearch ω msg n i) = some (j, gd) →
          T (lineG (ofR (rOfAns (ω.prfMsg msg))) j, msg) = some gd := by
  intro n
  induction n with
  | zero =>
    intro i κ _
    refine ⟨rfl, fun j gd h => ?_⟩
    simp [prSearch] at h
  | succ n ih =>
    intro i κ hκ
    set R0 := rOfAns (ω.prfMsg msg) with hR0
    have hline : (Pfam ω).line (ofR R0) i = lineG (ofR R0) i := rfl
    have hz : T (lineG (ofR R0) i, msg) = decFam ω (H (wireHMsg (rAt R0 i) msg)) := by
      rw [← ofR_rAt]; exact hT _ _
    rw [eval_prSearch_succ, ← hR0, ← hz]
    simp only [ewalk, hline]
    cases hc : κ (lineG (ofR R0) i, msg) with
    | some _ =>
      have hT0 : T (lineG (ofR R0) i, msg) = none := hκ _ (by rw [hc]; simp)
      rw [hT0]
      exact ih (i + 1) κ hκ
    | none =>
      cases hTz : T (lineG (ofR R0) i, msg) with
      | some g =>
        refine ⟨rfl, fun j gd h => ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; exact hTz
      | none =>
        refine ih (i + 1) _ fun z hz' => ?_
        by_cases e : (z, msg) = (lineG (ofR R0) i, msg)
        · have : z = lineG (ofR R0) i := congrArg Prod.fst e
          subst this; exact hTz
        · rw [Function.update_of_ne e] at hz'; exact hκ z hz'

/-! ### 4. The coupling invariant and the final bad event -/

/-- The coupling invariant between the detached state and the eager R97 core. -/
structure CInv (ω : Sec) (r0t : Message → G97) (T : G97 × Message → Option GoodDigest) (st : DetState)
    (c : Core G97 Message GoodDigest) : Prop where
  tinv : TInv (Pfam ω) r0t T c
  sd : ∀ y ∈ st.sd, y ∈ c.sd
  sdok : ∀ y ∈ st.sd, accOK ω y = true
  sig : ∀ m x, IsSignedAt c m x → st.sigPt m = some (toR x)
  tag : ∀ e ∈ st.tag3, ∀ gd, decFam ω e.2.2 = some gd →
    (ofR e.1, e.2.1, gd) ∈ advSeen c ∨ IsSignedAt c e.2.1 (ofR e.1)
  hl3Mod : st.l3Mod = l3Auth1ModV ω.v

theorem final_bad_imp {ω : Sec} {r0t : Message → G97} {T : G97 × Message → Option GoodDigest} {st : DetState}
    {c : Core G97 Message GoodDigest} (h : CInv ω r0t T st c) (hb : finalBadH st = true) : detBadH covGT c := by
  classical
  unfold finalBadH at hb
  obtain ⟨e, he, hbad⟩ := List.any_eq_true.mp hb
  unfold hmsgBadEntry at hbad
  rw [h.hl3Mod] at hbad
  cases hd : decodeHMsgFor (l3Auth1ModV ω.v) e.2.2 with
  | none => rw [hd] at hbad; cases hbad
  | some gd =>
    rw [hd] at hbad
    have hb2 := of_decide_eq_true hbad
    obtain ⟨hcov, hne⟩ := hb2
    obtain ⟨p, hp, hpos⟩ := covGT_samePos hcov
    have hacc : accOK ω gd = true := by rw [← accOK_pos ω hpos]; exact h.sdok p hp
    have hdec : decFam ω e.2.2 = some gd := by rw [decFam_eq, hd]; simp [hacc]
    have hns : ¬ IsSignedAt c e.2.1 (ofR e.1) := by
      intro hs; apply hne; rw [h.sig _ _ hs, toR_ofR]
    rcases h.tag e he gd hdec with hseen | hs
    · refine ⟨(ofR e.1, e.2.1, gd), hseen, fun hh => hns ?_, covGT_mono _ _ _ h.sd hcov⟩
      obtain ⟨k, hk | hk⟩ := hh
      · exact ⟨gd, Or.inr ⟨k, hk⟩⟩
      · exact ⟨gd, Or.inl hk⟩
    · exact absurd hs hns

end ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899.ProjH
