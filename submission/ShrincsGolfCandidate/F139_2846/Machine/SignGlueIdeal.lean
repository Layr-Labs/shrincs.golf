import ShrincsGolfCandidate.F139_2846.Machine.SignGluePreludeSpec
import ShrincsGolfCandidate.F139_2846.Machine.SignHtSchedule

namespace ShrincsGolfCandidate.F139_2846.Machine.SignGlue

open ShrincsGolf OracleComp
open BgsCode Digits DigitsCarry Requests Simplex Spec Base

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

/-- BGS returns the structured BGS portion and the full root used as the
first hypertree digest's child. -/
structure BgsComputation where
  run : Node → HMsgDecoded → OracleComp HashSpec (BgsSig × BitVec 256)
  output : ∀ h seed d, evalWithAnswerFn h (run seed d) =
    (bgsSignF h seed d, bgsRoot256F h seed (BitVec.ofNat 64 d.pos.val))
  cost : ∀ h seed d, qBlocks h (run seed d) = BGS_SIGN_COMPS ∧
    Spec.hashCalls h (run seed d) = BGS_SIGN_COMPS
  bounded : ∀ seed d, AllQueriesBounded (run seed d)

def assemble (a : Accepted) (bgs : BgsSig) (layers : SignHtSchedule.Layers) : Sig :=
  { toBgsSig := bgs, salt := a.salt, ht := layers,
    topQuot := topQuot (sibling a.cache (decodeHMsg a.answer).pos.val) }

def ht (seed : Node) (a : Accepted) (child : BitVec 256) :
    OracleComp HashSpec (Option SignHtSchedule.Layers) :=
  let pos := (decodeHMsg a.answer).pos.val
  SignHtSchedule.schedule seed pos child (auth a.cache pos)

def afterBgs (seed : Node) (a : Accepted) (b : BgsSig × BitVec 256) :
    OracleComp HashSpec (Option Sig) :=
  Option.map (assemble a b.1) <$> ht seed a b.2

def afterPrelude (bgs : BgsComputation) (seed : Node) :
    Option Accepted → OracleComp HashSpec (Option Sig)
  | none => pure none
  | some a => bgs.run seed (decodeHMsg a.answer) >>= afterBgs seed a

def ideal (prelude : PreludeComputation) (bgs : BgsComputation) (sk : SecretKey) (msg : Message) :
    OracleComp HashSpec (Option Sig) :=
  prelude.run sk msg >>= afterPrelude bgs (skSeedOf sk)

section
attribute [local irreducible] findCtrAux findCtrSteps messageCounter signSearchCostsF
  bgsSignF bgsRoot256F signHtLayerF findFtsCtrF SignHtSchedule.schedule decodeHMsg
  signWotsCallsF topHalfF

private def fromDigest (h : Hash) (seed : Node) (salt : Salt) (d : HMsgDecoded) : Option Sig :=
  (signHtLayerF h seed d.pos.val 0 (bgsRoot256F h seed (BitVec.ofNat 64 d.pos.val)) 0).bind fun (l₀, r₀) =>
    let q₀ := l₀.ctr / step 0
    (signHtLayerF h seed d.pos.val 1 r₀ q₀).bind fun (l₁, r₁) =>
      let q₁ := q₀ + l₁.ctr / step 1
      (signHtLayerF h seed d.pos.val 2 r₁ q₁).bind fun (l₂, r₂) =>
        let q₂ := q₁ + l₂.ctr / step 2
        (signHtLayerF h seed d.pos.val 3 r₂ q₂).bind fun (l₃, _) =>
          let node := if d.pos.val / 2 ^ 36 % 2 = 0 then topHalfF h seed 1 else topHalfF h seed 0
          some ⟨bgsSignF h seed d, salt, SignHtSchedule.collect l₀ l₁ l₂ l₃, topQuot node, true⟩

private theorem signStruct_bind (h : Hash) (sk : SecretKey) (msg : Message) :
    signStructF h sk msg = (messageCounter h sk msg >>= fun i =>
      let salt := foldSalt (baseSalt h sk msg) i
      fromDigest h (skSeedOf sk) salt (decodeHMsg (h (reqHMsgFolded salt msg)))) := by
  unfold signStructF messageCounter baseSalt fromDigest
  rfl

private theorem spec_assemble (h : Hash) (seed : Node) (d : HMsgDecoded)
    (salt : Salt) (a : Accepted) (hSalt : a.salt = salt) (hDec : decodeHMsg a.answer = d)
    (hCache : CacheRefines h seed a.cache) :
    (SignHtSchedule.spec h seed d.pos.val (bgsRoot256F h seed (BitVec.ofNat 64 d.pos.val))).map
      (assemble a (bgsSignF h seed d)) = fromDigest h seed salt d := by
  unfold SignHtSchedule.spec fromDigest
  cases signHtLayerF h seed d.pos.val 0 (bgsRoot256F h seed (BitVec.ofNat 64 d.pos.val)) 0 with
  | none => rfl
  | some ar =>
    obtain ⟨l₀, r₀⟩ := ar
    simp only [Option.bind]
    cases signHtLayerF h seed d.pos.val 1 r₀ (l₀.ctr / step 0) with
    | none => rfl
    | some br =>
      obtain ⟨l₁, r₁⟩ := br
      simp only [Option.bind]
      cases signHtLayerF h seed d.pos.val 2 r₁ (l₀.ctr / step 0 + l₁.ctr / step 1) with
      | none => rfl
      | some cr =>
        obtain ⟨l₂, r₂⟩ := cr
        simp only [Option.bind]
        cases signHtLayerF h seed d.pos.val 3 r₂
          (l₀.ctr / step 0 + l₁.ctr / step 1 + l₂.ctr / step 2) with
        | none => rfl
        | some dr =>
          obtain ⟨l₃, r₃⟩ := dr
          simp only [Option.map_some, Option.bind, assemble, hSalt, hDec,
            sibling_eq hCache]

theorem ideal_output (prelude : PreludeComputation) (bgs : BgsComputation)
    (h : Hash) (sk : SecretKey) (msg : Message) :
    evalWithAnswerFn h (ideal prelude bgs sk msg) = signStructF h sk msg := by
  have hp := prelude.output h sk msg
  rw [ideal, evalWithAnswerFn_bind, signStruct_bind]
  cases hf : messageCounter h sk msg <;> cases ha : evalWithAnswerFn h (prelude.run sk msg)
  · rfl
  · rw [hf, ha] at hp
    exact False.elim hp
  · rw [hf, ha] at hp
    exact False.elim hp
  · rename_i i a
    rw [hf, ha] at hp
    obtain ⟨hSalt, hAns, hCache⟩ := hp
    let seed := skSeedOf sk
    let d := decodeHMsg a.answer
    let root := bgsRoot256F h seed (BitVec.ofNat 64 d.pos.val)
    change evalWithAnswerFn h (bgs.run seed d >>= afterBgs seed a) = _
    rw [evalWithAnswerFn_bind, bgs.output, afterBgs, evalWithAnswerFn_map]
    change (evalWithAnswerFn h (SignHtSchedule.schedule seed d.pos.val root (auth a.cache d.pos.val))).map
      (assemble a (bgsSignF h seed d)) = _
    rw [SignHtSchedule.eval_schedule _ _ _ _ _ (auth_eq hCache _ d.pos.isLt)]
    have hd : d = decodeHMsg (h (reqHMsgFolded (foldSalt (baseSalt h sk msg) i) msg)) :=
      congrArg decodeHMsg (hAns.trans (congrArg (fun s => h (reqHMsgFolded s msg)) hSalt))
    exact (spec_assemble h seed d _ a hSalt rfl hCache).trans
      (congrArg (fromDigest h seed (foldSalt (baseSalt h sk msg) i)) hd)

private theorem wots_bill (h : Hash) (sk : SecretKey) (msg : Message) :
    (signSearchCostsF h sk msg).2 = (messageCounter h sk msg).map (fun i =>
      signWotsCallsF h (skSeedOf sk)
        (decodeHMsg (h (reqHMsgFolded (foldSalt (baseSalt h sk msg) i) msg))).pos.val) := by
  unfold signSearchCostsF messageCounter baseSalt
  rfl

theorem ideal_cost (prelude : PreludeComputation) (bgs : BgsComputation)
    (h : Hash) (sk : SecretKey) (msg : Message) :
    qBlocks h (ideal prelude bgs sk msg) ≤ signCompBoundF h sk msg ∧
      signCallsF h sk msg ≤ Spec.hashCalls h (ideal prelude bgs sk msg) := by
  let seed := skSeedOf sk
  let hmsg := (signSearchCostsF h sk msg).1
  have hp := prelude.output h sk msg
  have ⟨hpBlocks, hpCalls⟩ := prelude.cost h sk msg
  simp only [ideal, qBlocks_bind, Base.hashCalls_bind, hpBlocks, hpCalls, signCompBoundF,
    signCallsF, wots_bill]
  cases hf : messageCounter h sk msg <;> cases ha : evalWithAnswerFn h (prelude.run sk msg)
  · simp only [Option.map_none, Option.getD_none, afterPrelude, qBlocks_pure, Base.hashCalls_pure,
      Nat.add_zero]
    omega
  · rw [hf, ha] at hp
    exact False.elim hp
  · rw [hf, ha] at hp
    exact False.elim hp
  · rename_i i a
    rw [hf, ha] at hp
    obtain ⟨hSalt, hAns, hCache⟩ := hp
    let d := decodeHMsg a.answer
    let root := bgsRoot256F h seed (BitVec.ofNat 64 d.pos.val)
    let bill := signWotsCallsF h seed d.pos.val
    have hd : d = decodeHMsg (h (reqHMsgFolded (foldSalt (baseSalt h sk msg) i) msg)) :=
      congrArg decodeHMsg (hAns.trans (congrArg (fun s => h (reqHMsgFolded s msg)) hSalt))
    simp only [Option.map_some, Option.getD_some, ← hd]
    change 1 + KEYGEN_COMPS + hmsg + qBlocks h (bgs.run seed d >>= afterBgs seed a) ≤
        SIGN_DET_COMPS + hmsg + bill ∧
      1 + hmsg + bill ≤ 1 + KEYGEN_CALLS + hmsg +
        Spec.hashCalls h (bgs.run seed d >>= afterBgs seed a)
    obtain ⟨hc₁, hc₂⟩ := bgs.cost h seed d
    simp only [qBlocks_bind, Base.hashCalls_bind, bgs.output, afterBgs,
      Base.qBlocks_map, Base.hashCalls_map]
    change 1 + KEYGEN_COMPS + hmsg + (qBlocks h (bgs.run seed d) + qBlocks h (ht seed a root)) ≤
        SIGN_DET_COMPS + hmsg + bill ∧
      1 + hmsg + bill ≤ 1 + KEYGEN_CALLS + hmsg +
        (Spec.hashCalls h (bgs.run seed d) + Spec.hashCalls h (ht seed a root))
    rw [hc₁, hc₂]
    have hc := SignHtSchedule.schedule_cost h seed d.pos.val root _ (auth_eq hCache _ d.pos.isLt)
    rw [SignHtSchedule.trialBill_bgs] at hc
    change qBlocks h (ht seed a root) ≤ SignHtSchedule.deterministicBlocks + bill ∧
      bill ≤ Spec.hashCalls h (ht seed a root) at hc
    have hdet : 1 + KEYGEN_COMPS + BGS_SIGN_COMPS + SignHtSchedule.deterministicBlocks =
      SIGN_DET_COMPS := SignCosts.deterministic_blocks
    omega

end

theorem ideal_bounded (prelude : PreludeComputation) (bgs : BgsComputation) (sk : SecretKey) (msg : Message) :
    AllQueriesBounded (ideal prelude bgs sk msg) := by
  refine allQueriesBounded_bind (prelude.bounded sk msg) ?_
  rintro (_ | a)
  · trivial
  · refine allQueriesBounded_bind (bgs.bounded (skSeedOf sk) (decodeHMsg a.answer)) ?_
    intro b
    rw [afterBgs, map_eq_bind_pure_comp]
    exact allQueriesBounded_bind (SignHtSchedule.schedule_bounded _ _ _ _) fun _ => trivial

end ShrincsGolfCandidate.F139_2846.Machine.SignGlue
