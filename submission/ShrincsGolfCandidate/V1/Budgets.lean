import ShrincsGolf
import ShrincsGolfCandidate.V1.Images
import ShrincsGolfCandidate.V1.Digits
import ShrincsGolfCandidate.V1.Requests
import ShrincsGolfCandidate.V1.Spec

namespace ShrincsGolfCandidate.V1.Budgets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Digits Requests Spec
open scoped ENNReal BigOperators

set_option backward.isDefEq.respectTransparency false

def V1OutputRefines : Prop :=
  (∀ h sk, (evalWithAnswerFn h (Images.submission.run .keygen sk)).output = some (Spec.v1KeygenF h sk)) ∧
  (∀ h sk msg, (evalWithAnswerFn h (Images.submission.run .sign (sk, msg))).output = (Spec.v1SignStructF h sk msg).map Spec.encodeSig) ∧
  (∀ h msg pk sig, (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).output =
    if Spec.v1VerifyStructF h msg pk (Spec.decodeSig sig) then some () else none)

def V1CompressionBounds : Prop :=
  (∀ h sk, (evalWithAnswerFn h (Images.submission.run .keygen sk)).compressions ≤ 344063) ∧
  (∀ h sk msg, (evalWithAnswerFn h (Images.submission.run .sign (sk, msg))).compressions ≤ Spec.signCompBoundF h sk msg)

def V1QueriesBounded : Prop :=
  ∀ (p : Program) (input : Input Images.submission.sizes p),
    Spec.AllQueriesBounded (Images.submission.run p input)

private abbrev BoundedQuery := (n : Fin 6) × Bytes (64 * (n.val + 1))
private abbrev FinHash := BoundedQuery → BitVec 256

@[instance_reducible] private noncomputable def tableSampler : SampleableType FinHash := by
  classical
  exact inferInstance

private noncomputable def drawTable : ProbComp FinHash := @uniformSample _ tableSampler

private def bounded (q : Query) (hq : q.1 < 6) : BoundedQuery :=
  ⟨⟨q.1, hq⟩, q.2⟩

private def extend (c : QueryCache HashSpec) (f : FinHash) : Hash :=
  fun q => (c q).getD (if hq : q.1 < 6 then f (bounded q hq) else 0)

private theorem bounded_ne {q r : Query} (hne : q ≠ r) (hq : q.1 < 6) (hr : r.1 < 6) :
    bounded q hq ≠ bounded r hr := by
  intro he
  exact hne (congrArg (fun b : BoundedQuery => (⟨b.1.val, b.2⟩ : Query)) he)

private theorem extend_update (c : QueryCache HashSpec) (f : FinHash) (q : Query)
    (hq : q.1 < 6) (hc : c q = none) (v : BitVec 256) :
    extend (c.cacheQuery q v) f = extend c (Function.update f (bounded q hq) v) := by
  classical
  funext r
  by_cases e : q = r
  · subst r
    simp [extend, QueryCache.cacheQuery, hc, hq]
  · by_cases hr : r.1 < 6
    · simp [extend, QueryCache.cacheQuery, hr, Function.update_of_ne (Ne.symm e),
        Function.update_of_ne (bounded_ne (Ne.symm e) hr hq)]
    · simp [extend, QueryCache.cacheQuery, hr, Function.update_of_ne (Ne.symm e)]

private theorem resample {D : Type} [Fintype D] [DecidableEq D]
    [SampleableType (D → BitVec 256)] {α : Type} (q : D) (k : (D → BitVec 256) → ProbComp α) :
    𝒮[do let v ← $ᵗ BitVec 256; let f ← $ᵗ (D → BitVec 256); k (Function.update f q v)] =
      𝒮[($ᵗ (D → BitVec 256)) >>= k] := by
  have h := evalSPMF_uniformSample_bind_update (R := BitVec 256) q
  have he := congrArg (fun m => m >>= fun t => 𝒮[k t]) h
  simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using he

attribute [local irreducible] tableSampler drawTable extend

private theorem drawTable_no_failure : Pr[⊥ | drawTable] = 0 := by
  unfold drawTable
  exact @probFailure_uniformSample FinHash tableSampler

private theorem eager {α : Type} (program : OracleComp HashSpec α)
    (all : AllQueriesBounded program) (c : QueryCache HashSpec) :
    𝒮[(simulateQ HashSpec.randomOracle program).run' c] =
      𝒮[drawTable >>= fun f => pure (evalWithAnswerFn (extend c f) program)] := by
  classical
  induction program using OracleComp.inductionOn generalizing c with
  | pure a =>
    apply evalSPMF_ext
    intro y
    simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure, evalWithAnswerFn_pure,
      probOutput_bind_const, drawTable_no_failure, tsub_zero, one_mul]
  | query_bind q k ih =>
    have hq : q.1 < 6 := all.1
    have hk (v : BitVec 256) : AllQueriesBounded (k v) := all.2 v
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]
    change 𝒮[(HashSpec.randomOracle q).run c >>= fun u =>
      (simulateQ HashSpec.randomOracle (k u.1)).run' u.2] = _
    rw [randomOracle.run_eq]
    have answer (h : Hash) :
        evalWithAnswerFn h (liftM (HashSpec.query q) >>= k) =
          evalWithAnswerFn h (k (h q)) := by
      rw [evalWithAnswerFn_bind,
        show evalWithAnswerFn h (liftM (HashSpec.query q)) = h q from simulateQ_spec_query h q]
    simp only [answer]
    cases hc : c q with
    | some v =>
      simp only [pure_bind]
      simpa only [show ∀ f, extend c f q = v by intro f; simp [extend, hc]] using ih v (hk v) c
    | none =>
      simp only [bind_assoc, pure_bind]
      let next : FinHash → ProbComp α := fun f =>
        pure (evalWithAnswerFn (extend c f) (k (extend c f q)))
      trans 𝒮[do let v ← $ᵗ BitVec 256; let f ← drawTable; next (Function.update f (bounded q hq) v)]
      · apply evalSPMF_bind_congr' _
        intro v
        rw [ih v (hk v) (c.cacheQuery q v)]
        apply evalSPMF_bind_congr' _
        intro f
        have hval : extend c (Function.update f (bounded q hq) v) q = v := by
          simp [extend, hc, hq]
        simp only [next, hval, extend_update c f q hq hc v]
      · unfold drawTable
        exact @resample BoundedQuery _ _ tableSampler α (bounded q hq) next

private theorem honest_bounded (hbnd : V1QueriesBounded) (sk : SecretKey) (msg : Message) :
    AllQueriesBounded (Images.submission.honest sk msg) := by
  unfold Submission.honest
  apply allQueriesBounded_bind (hbnd .keygen sk)
  intro kg
  split
  · apply allQueriesBounded_bind (hbnd .sign (sk, msg))
    intro sg
    split
    · apply allQueriesBounded_bind (hbnd .verify _)
      intro vr
      exact allQueriesBounded_pure _
    · exact allQueriesBounded_pure _
  · exact allQueriesBounded_pure _

private theorem every_message_bounded (hbnd : V1QueriesBounded) (sk : SecretKey) :
    AllQueriesBounded (Images.submission.everyMessageSucceeds sk) := by
  have loop (messages : List Message) (ok : Bool) :
      AllQueriesBounded (forIn messages ok fun msg yes => do
        let result ← Images.submission.honest sk msg
        pure (ForInStep.yield (yes && result.success))) := by
    induction messages generalizing ok with
    | nil => exact allQueriesBounded_pure _
    | cons msg messages ih =>
      rw [List.forIn_cons]
      simp only [bind_assoc, pure_bind]
      exact allQueriesBounded_bind (honest_bounded hbnd sk msg) (fun _ => ih _)
  simpa only [Submission.everyMessageSucceeds, bind_pure] using loop Finset.univ.toList true

private theorem all_messages_success (sk : SecretKey) (h : Hash)
    (honest : ∀ msg, (evalWithAnswerFn h (Images.submission.honest sk msg)).success = true) :
    evalWithAnswerFn h (Images.submission.everyMessageSucceeds sk) = true := by
  have loop (messages : List Message) :
      evalWithAnswerFn h (forIn messages true fun msg ok => do
        let result ← Images.submission.honest sk msg
        pure (ForInStep.yield (ok && result.success))) = true := by
    induction messages with
    | nil => simp only [List.forIn_nil, evalWithAnswerFn_pure]
    | cons msg messages ih =>
      rw [List.forIn_cons]
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, honest, Bool.and_true]
      exact ih
  simpa only [Submission.everyMessageSucceeds, bind_pure] using loop Finset.univ.toList

private theorem honest_success (href : V1OutputRefines) (h : Hash)
    (sk : SecretKey) (msg : Message) (s : Sig) (hs : v1SignStructF h sk msg = some s) :
    (evalWithAnswerFn h (Images.submission.honest sk msg)).success = true := by
  simp only [Submission.honest, evalWithAnswerFn_bind, href.1 h sk, href.2.1 h sk msg,
    hs, Option.map_some, evalWithAnswerFn_pure]
  rw [href.2.2, decodeSig_encodeSig, v1VerifyStructF_v1SignStructF h sk msg s hs]
  rfl

private theorem sign_bound_add (h : Hash) (sk : SecretKey) (msg : Message) :
    signCompBoundF h sk msg ≤
      3358711 + hmsgGrindStepsF h (loNode (h (reqPrfMsg (skPrf sk) msg))) msg := by
  have steps (l lf : Nat) (ta : BitVec 64) (cr : Node) : grindStepsF h l lf ta cr ≤ 65536 := by
    unfold grindStepsF
    split
    · rename_i ctr d _
      have ht := ctr.isLt
      change ctr.toNat < 65536 at ht
      omega
    · exact le_rfl
  unfold signCompBoundF
  dsimp only
  split
  · rename_i hnone
    unfold hmsgGrindStepsF
    rw [hnone]
    omega
  · rename_i ctr r dig hsome
    have hsum : (∑ l : Fin 5, grindStepsF h l.val
        ((((parseDigest dig).1 >>> (8 * l.val)) &&& 255#64).toNat)
        ((parseDigest dig).1 >>> (8 * (l.val + 1)))
        (if l.val = 0 then forsRootF h sk (parseDigest dig).1
         else xmssRootF h sk (l.val - 1) ((parseDigest dig).1 >>> (8 * l.val)))) ≤ 5 * 65536 := by
      calc _ ≤ ∑ _l : Fin 5, 65536 := Finset.sum_le_sum (fun l _ => steps _ _ _ _)
        _ = 5 * 65536 := by simp
    omega

private theorem honest_keygen_budget (hcomp : V1CompressionBounds) (h : Hash)
    (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (Images.submission.honest sk msg)).compressions .keygen ≤ BUDGET_KEYGEN := by
  simp only [Submission.honest, evalWithAnswerFn_bind]
  split
  · simp only [evalWithAnswerFn_bind]
    split <;> simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure,
      Function.update_apply, reduceCtorEq, ↓reduceIte]
    all_goals exact (hcomp.1 h sk).trans (by decide)
  · simp only [evalWithAnswerFn_pure, Function.update_self]
    exact (hcomp.1 h sk).trans (by decide)

private theorem honest_sign_budget (hcomp : V1CompressionBounds) (h : Hash)
    (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (Images.submission.honest sk msg)).compressions .sign ≤
      3358711 + hmsgGrindStepsF h (loNode (h (reqPrfMsg (skPrf sk) msg))) msg := by
  simp only [Submission.honest, evalWithAnswerFn_bind]
  split
  · simp only [evalWithAnswerFn_bind]
    split <;> simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure,
      Function.update_apply, reduceCtorEq, ↓reduceIte]
    all_goals exact (hcomp.2 h sk msg).trans (sign_bound_add h sk msg)
  · simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte]
    exact Nat.zero_le _

private theorem moment_of_bound (budget count : Nat) (positive : 0 < budget)
    (bound : count ≤ budget) :
    (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) * count / budget) ≤
      (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER := by
  rw [← ENNReal.rpow_natCast]
  apply ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
  apply (div_le_iff₀ (by exact_mod_cast positive : (0 : ℝ) < budget)).mpr
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast bound) (Nat.cast_nonneg _)

private theorem expectation_bind {α β : Type} (p : ProbComp α) (k : α → ProbComp β)
    (value : β → ENNReal) :
    expectedValue (p >>= k) value = expectedValue p (fun a => expectedValue (k a) value) := by
  simp only [expectedValue_def, probOutput_bind_eq_tsum, ← ENNReal.tsum_mul_right,
    ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

private theorem expectation_pure {α : Type} (x : α) (value : α → ENNReal) :
    expectedValue (pure x : ProbComp α) value = value x := by
  let _ : DecidableEq α := Classical.decEq α
  simp [expectedValue_def, probOutput_pure, ite_mul]

private theorem event_eq_of_law' {α : Type} {p q : ProbComp α} (e : 𝒮[p] = 𝒮[q])
    (event : α → Prop) : Pr[event | p] = Pr[event | q] := by
  simp only [probEvent_def, e]

private def splitAt (a b : Nat) : BitVec (a + b) ≃ BitVec a × BitVec b where
  toFun x := (x.extractLsb' 0 a, x.extractLsb' a b)
  invFun x := x.2 ++ x.1
  left_inv x := BitVec.extractLsb'_append_extractLsb'
  right_inv x := by
    apply Prod.ext
    · change (x.2 ++ x.1).extractLsb' 0 a = x.1
      rw [BitVec.extractLsb'_append_eq_of_add_le (by omega), BitVec.extractLsb'_eq_self]
    · change (x.2 ++ x.1).extractLsb' a b = x.2
      rw [BitVec.extractLsb'_append_eq_of_le (by omega), Nat.sub_self, BitVec.extractLsb'_eq_self]

private def splitPow : BitVec 256 ≃ BitVec 16 × (BitVec 48 × BitVec 192) :=
  ((splitAt 192 64).trans (Equiv.prodCongr (Equiv.refl _) (splitAt 16 48))).trans
    { toFun := fun ⟨lo, mid, hi⟩ => (mid, (hi, lo))
      invFun := fun ⟨mid, hi, lo⟩ => (lo, mid, hi)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem uniform_powField : 𝒮[powField <$> ($ᵗ BitVec 256)] = 𝒮[$ᵗ BitVec 16] := by
  have hs := evalSPMF_map_bijective_uniform_cross (BitVec 256) splitPow splitPow.bijective
  have he : Prod.fst ∘ splitPow = powField := by
    funext a
    change (a.extractLsb' 192 64).extractLsb' 0 16 = a.extractLsb' 192 16
    exact BitVec.extractLsb'_extractLsb'_of_le (by decide)
  calc
    _ = 𝒮[Prod.fst <$> (splitPow <$> ($ᵗ BitVec 256))] := by
      rw [Functor.map_map]
      change _ = 𝒮[(Prod.fst ∘ splitPow) <$> ($ᵗ BitVec 256)]
      rw [he]
    _ = 𝒮[Prod.fst <$> ($ᵗ (BitVec 16 × (BitVec 48 × BitVec 192)))] := by
      have hm := congrArg (fun d => Prod.fst <$> d) hs
      simpa only [evalSPMF_map] using hm
    _ = _ := evalSPMF_map_fst_uniformSample_prod

private def badPow (a : BitVec 256) : Prop := powField a ≠ 0#16

private theorem badPow_rate :
    Pr[badPow | ($ᵗ BitVec 256)] = (65535 : ENNReal) / 65536 := by
  have hc : Fintype.card (BitVec 16) = 65536 := by
    let e : BitVec 16 ≃ Fin (2 ^ 16) := ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩
    rw [Fintype.card_congr e, Fintype.card_fin]; decide
  have hgood : (Finset.univ.filter (fun x : BitVec 16 => x = 0#16)).card = 1 := by
    simp [Finset.filter_eq']
  have hb : (Finset.univ.filter (fun x : BitVec 16 => x ≠ 0#16)).card = 65535 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitVec 16)))
      (fun x : BitVec 16 => x = 0#16)
    rw [Finset.card_univ, hc, hgood] at h
    omega
  change Pr[(fun x : BitVec 16 => x ≠ 0#16) ∘ powField | ($ᵗ BitVec 256)] = _
  rw [← probEvent_map, event_eq_of_law' uniform_powField, probEvent_uniformSample, hb, hc]
  norm_num

private theorem uniform_all_badPow (n : Nat) :
    Pr[fun f : Fin n → BitVec 256 => ∀ i, badPow (f i) | ($ᵗ (Fin n → BitVec 256))] =
      ((65535 : ENNReal) / 65536) ^ n := by
  classical
  let e : {f : Fin n → BitVec 256 // ∀ i, badPow (f i)} ≃
      (Fin n → {a : BitVec 256 // badPow a}) :=
    ⟨fun f i => ⟨f.val i, f.property i⟩, fun g => ⟨fun i => (g i).val, fun i => (g i).property⟩,
      by intro _; rfl, by intro _; rfl⟩
  rw [← badPow_rate]
  simp only [probEvent_uniformSample, ← Fintype.card_subtype]
  rw [Fintype.card_congr e, Fintype.card_pi_const, Fintype.card_pi_const]
  simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow, Nat.cast_pow]

private def prfCoordinate (sk : SecretKey) (msg : Message) : BoundedQuery :=
  bounded (reqPrfMsg (skPrf sk) msg) (by change 0 < 6; decide)

private def hmsgQuery (r0 : Node) (msg : Message) (c : Fin HMSG_GRIND_MAX) : Query :=
  reqHMsg (randStep r0 c.val) msg

private def hmsgCoordinate (r0 : Node) (msg : Message) (c : Fin HMSG_GRIND_MAX) : BoundedQuery :=
  bounded (hmsgQuery r0 msg c) (by change 0 < 6; decide)

private def word2Of (q : Query) : BitVec 64 :=
  q.2.extractLsb' 128 64

private theorem word2Of_qBlock1 (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    word2Of (qBlock1 w0 w1 w2 w3 w4 w5 w6 w7) = w2 := by
  have h := unpackWord_packWords ![w0, w1, w2, w3, w4, w5, w6, w7] ⟨2, by decide⟩
  simpa [word2Of, qBlock1, unpackWord] using h

private theorem hmsgCoordinate_ne_prfCoordinate (sk : SecretKey) (r0 : Node) (msg : Message)
    (c : Fin HMSG_GRIND_MAX) :
    hmsgCoordinate r0 msg c ≠ prfCoordinate sk msg := by
  intro he
  have hq : hmsgQuery r0 msg c = reqPrfMsg (skPrf sk) msg :=
    congrArg (fun b : BoundedQuery => (⟨b.1.val, b.2⟩ : Query)) he
  have ht := congrArg tagOf hq
  rw [hmsgQuery, tagOf_reqHMsg, tagOf_reqPrfMsg] at ht
  omega

private theorem hmsgCoordinate_injective (r0 : Node) (msg : Message) :
    Function.Injective (hmsgCoordinate r0 msg) := by
  intro i j he
  have hword := congrArg (fun b : BoundedQuery => word2Of ⟨b.1.val, b.2⟩) he
  change word2Of (hmsgQuery r0 msg i) = word2Of (hmsgQuery r0 msg j) at hword
  simp only [hmsgQuery, reqHMsg, word2Of_qBlock1, randStep] at hword
  have hxor : BitVec.ofNat 64 i.val = BitVec.ofNat 64 j.val := by
    have := congrArg (r0.1 ^^^ ·) hword
    simpa only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] using this
  have hn := congrArg BitVec.toNat hxor
  have hi : i.val < 2 ^ 64 := lt_trans i.isLt (by decide : HMSG_GRIND_MAX < 2 ^ 64)
  have hj : j.val < 2 ^ 64 := lt_trans j.isLt (by decide : HMSG_GRIND_MAX < 2 ^ 64)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hn
  exact Fin.ext hn

private theorem drawTable_resample (q : BoundedQuery) :
    𝒮[drawTable] =
      𝒮[do let v ← $ᵗ BitVec 256; let f ← drawTable; pure (Function.update f q v)] := by
  have h := @resample BoundedQuery _ _ tableSampler FinHash q pure
  simpa only [drawTable, bind_pure] using h.symm

private theorem hmsg_prefix_bad_prob (r0 : Node) (msg : Message) (n : Nat) (hn : n ≤ HMSG_GRIND_MAX) :
    Pr[fun f : FinHash => ∀ i : Fin n, badPow (f (hmsgCoordinate r0 msg ⟨i.val, lt_of_lt_of_le i.isLt hn⟩)) |
        drawTable] =
      ((65535 : ENNReal) / 65536) ^ n := by
  classical
  let coord : Fin n → BoundedQuery := fun i => hmsgCoordinate r0 msg ⟨i.val, lt_of_lt_of_le i.isLt hn⟩
  have hinj : Function.Injective coord := by
    intro i j he
    have := hmsgCoordinate_injective r0 msg he
    exact Fin.ext (congrArg Fin.val this)
  have hlaw : 𝒮[(fun f : FinHash => f ∘ coord) <$> drawTable] =
      𝒮[$ᵗ (Fin n → BitVec 256)] := by
    rw [map_eq_bind_pure_comp]
    unfold drawTable
    exact @evalSPMF_uniformSample_map_comp_injective (Fin n) BoundedQuery (BitVec 256)
      _ _ _ _ _ _ tableSampler _ hinj
  change Pr[(fun g : Fin n → BitVec 256 => ∀ i, badPow (g i)) ∘ (fun f => f ∘ coord) | drawTable] = _
  rw [← probEvent_map, event_eq_of_law' hlaw, uniform_all_badPow]

private theorem hmsg_steps_bounds (h : Hash) (r0 : Node) (msg : Message) :
    1 ≤ hmsgGrindStepsF h r0 msg ∧ hmsgGrindStepsF h r0 msg ≤ HMSG_GRIND_MAX := by
  unfold hmsgGrindStepsF
  cases hg : grindHMsgF h r0 msg with
  | none => exact ⟨by decide, le_rfl⟩
  | some res =>
    rcases res with ⟨ctr, r, dig⟩
    obtain ⟨hlt, _⟩ := grindHMsgF_spec h r0 msg ctr r dig hg
    omega

private theorem hmsg_steps_gt_imp_bad (h : Hash) (r0 : Node) (msg : Message) {k : Nat}
    (hk : k + 1 < hmsgGrindStepsF h r0 msg) :
    ∀ i < k + 1, badPow (h (reqHMsg (randStep r0 i) msg)) := by
  unfold hmsgGrindStepsF at hk
  cases hg : grindHMsgF h r0 msg with
  | none =>
    rw [hg] at hk
    have hall := (grindHMsgF_none_iff h r0 msg).mp hg
    intro i hi
    exact hall i (lt_trans hi hk)
  | some res =>
    rcases res with ⟨ctr, r, dig⟩
    rw [hg] at hk
    obtain ⟨_, _, _, _, hmin⟩ := grindHMsgF_spec h r0 msg ctr r dig hg
    intro i hi
    exact hmin i (by omega)

private theorem rpow_telescope (r : ℝ) (m : Nat) (hm : 1 ≤ m) :
    r ^ m = r + ∑ k ∈ Finset.range (m - 1), (r - 1) * r ^ (k + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    ring

private theorem hmsg_geom_series_le_two :
    let r : ℝ := (2 : ℝ) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / BUDGET_SIGN)
    r + ∑ k ∈ Finset.range (HMSG_GRIND_MAX - 1),
      ((65535 : ℝ) / 65536) ^ (k + 1) * ((r - 1) * r ^ (k + 1)) ≤ 2 := by
  intro r
  have hr_ge : (1 : ℝ) ≤ r := by
    change (1 : ℝ) ≤ (2 : ℝ) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / BUDGET_SIGN)
    exact Real.one_le_rpow (by norm_num) (by positivity)
  have hlog2 : Real.log 2 ≤ 1 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr h2
  have hr_le : r ≤ (3744996 : ℝ) / 3744980 := by
    have hx : (COMPRESSION_TAIL_PARAMETER : ℝ) / BUDGET_SIGN = (16 : ℝ) / 3744996 := by
      unfold COMPRESSION_TAIL_PARAMETER BUDGET_SIGN; norm_num
    have hexp : r ≤ Real.exp ((16 : ℝ) / 3744996) := by
      dsimp only [r]
      rw [hx, Real.rpow_def_of_pos (by norm_num)]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hinv : (1 : ℝ) - (16 : ℝ) / 3744996 ≤ Real.exp (-((16 : ℝ) / 3744996)) := by
      have := Real.add_one_le_exp (-((16 : ℝ) / 3744996))
      linarith
    have hrec : Real.exp ((16 : ℝ) / 3744996) ≤ (3744996 : ℝ) / 3744980 := by
      have hpos : (0 : ℝ) < 1 - (16 : ℝ) / 3744996 := by norm_num
      have := inv_anti₀ hpos hinv
      rw [Real.exp_neg, inv_inv] at this
      exact this.trans (by norm_num)
    exact hexp.trans hrec
  set q : ℝ := (65535 : ℝ) / 65536
  have hqr_nonneg : 0 ≤ q * r := by positivity
  have hqr_lt : q * r < 1 := by
    have : q * r ≤ q * ((3744996 : ℝ) / 3744980) :=
      mul_le_mul_of_nonneg_left hr_le (by positivity)
    linarith [show q * ((3744996 : ℝ) / 3744980) < 1 by dsimp only [q]; norm_num]
  have hsum_eq :
      ∑ k ∈ Finset.range (HMSG_GRIND_MAX - 1), q ^ (k + 1) * ((r - 1) * r ^ (k + 1)) =
      (r - 1) * (q * r) * ∑ k ∈ Finset.range (HMSG_GRIND_MAX - 1), (q * r) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, pow_succ, pow_succ]
    ring
  have hgeom : ∑ k ∈ Finset.range (HMSG_GRIND_MAX - 1), (q * r) ^ k ≤ 1 / (1 - q * r) := by
    rw [geom_sum_eq (ne_of_lt hqr_lt)]
    have hden : 0 < 1 - q * r := sub_pos.mpr hqr_lt
    rw [show ((q * r) ^ (HMSG_GRIND_MAX - 1) - 1) / (q * r - 1) =
        (1 - (q * r) ^ (HMSG_GRIND_MAX - 1)) / (1 - q * r) by
          rw [← neg_div_neg_eq, neg_sub, neg_sub]]
    apply div_le_div_of_nonneg_right _ (le_of_lt hden)
    linarith [pow_nonneg hqr_nonneg (HMSG_GRIND_MAX - 1)]
  have hbound : r + (r - 1) * (q * r) * (1 / (1 - q * r)) ≤ 2 := by
    have hden : 0 < 1 - q * r := sub_pos.mpr hqr_lt
    have heq : r + (r - 1) * (q * r) * (1 / (1 - q * r)) = r * (1 - q) / (1 - q * r) := by
      field_simp [ne_of_gt hden]; ring
    rw [heq, div_le_iff₀ hden]
    have : r * (1 - q) ≤ 2 * (1 - q * r) := by
      dsimp only [q]
      nlinarith
    exact this
  calc r + ∑ k ∈ Finset.range (HMSG_GRIND_MAX - 1), q ^ (k + 1) * ((r - 1) * r ^ (k + 1))
      = r + (r - 1) * (q * r) * ∑ k ∈ Finset.range (HMSG_GRIND_MAX - 1), (q * r) ^ k := by
        rw [hsum_eq]
    _ ≤ r + (r - 1) * (q * r) * (1 / (1 - q * r)) := by
        have hfac : 0 ≤ (r - 1) * (q * r) := mul_nonneg (sub_nonneg.mpr hr_ge) hqr_nonneg
        linarith [mul_le_mul_of_nonneg_left hgeom hfac]
    _ ≤ 2 := hbound

/-- Geometric MGF bound for the FORS+C `H_MSG` grind:
`E[2^(16 * (3358711 + hmsgGrindStepsF) / BUDGET_SIGN)] ≤ 2^16`.
Here `3358711 = 3031031 + 5 * 65536` leaves `386,285` compressions of headroom
(`2^(16 * 386285 / 3744996) ≈ 3.139`), while `E[2^(16 * G / 3744996)] ≈ 1.2408` for `G ~ Geom(2^-16)`. -/
private theorem hmsg_mgf_bound (sk : SecretKey) (msg : Message) :
    expectedValue drawTable (fun f =>
      (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) *
        ((3358711 + hmsgGrindStepsF (extend ∅ f)
          (loNode (extend ∅ f (reqPrfMsg (skPrf sk) msg))) msg : Nat) : ℝ) / BUDGET_SIGN)) ≤
      (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER := by
  classical
  have hres := drawTable_resample (prfCoordinate sk msg)
  have hcongr : ∀ g : FinHash → ENNReal,
      expectedValue drawTable g =
      expectedValue ($ᵗ BitVec 256) (fun v =>
        expectedValue drawTable (fun f => g (Function.update f (prfCoordinate sk msg) v))) := by
    intro g
    calc expectedValue drawTable g
        = expectedValue (do let v ← $ᵗ BitVec 256; let f ← drawTable;
            pure (Function.update f (prfCoordinate sk msg) v)) g := by
          simp only [expectedValue_def, probOutput_def, hres]
      _ = _ := by
          rw [expectation_bind]
          congr 1; funext v
          rw [expectation_bind]
          simp only [expectation_pure]
  rw [hcongr]
  apply expectedValue_le_of_le
  intro v
  set r0 : Node := loNode v
  set r : ℝ := (2 : ℝ) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / BUDGET_SIGN)
  set cbase : ENNReal := (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) * (3358711 : ℝ) / BUDGET_SIGN)
  have hr_ge : (1 : ℝ) ≤ r := Real.one_le_rpow (by norm_num) (by positivity)
  have hr_nonneg : (0 : ℝ) ≤ r := by linarith
  have hsplit_pow (m : Nat) :
      (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) * ((3358711 + m : Nat) : ℝ) / BUDGET_SIGN) =
      ENNReal.ofReal (r ^ m) * cbase := by
    have hexp : (COMPRESSION_TAIL_PARAMETER : ℝ) * ((3358711 + m : Nat) : ℝ) / BUDGET_SIGN =
        (COMPRESSION_TAIL_PARAMETER : ℝ) * (3358711 : ℝ) / BUDGET_SIGN +
        (m : ℝ) * ((COMPRESSION_TAIL_PARAMETER : ℝ) / BUDGET_SIGN) := by
      push_cast; ring
    rw [hexp, ENNReal.rpow_add _ _ (by norm_num) (by norm_num), mul_comm]
    congr 1
    rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_pow hr_nonneg, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 2; ring
  have hprf (f : FinHash) :
      extend ∅ (Function.update f (prfCoordinate sk msg) v) (reqPrfMsg (skPrf sk) msg) = v := by
    have hq : (reqPrfMsg (skPrf sk) msg).1 < 6 := by change 0 < 6; decide
    simp [extend, prfCoordinate, hq]
  have hhmsg (f : FinHash) (c : Fin HMSG_GRIND_MAX) :
      extend ∅ (Function.update f (prfCoordinate sk msg) v) (hmsgQuery r0 msg c) =
      f (hmsgCoordinate r0 msg c) := by
    have hq : (hmsgQuery r0 msg c).1 < 6 := by change 0 < 6; decide
    simp [extend, hmsgCoordinate, hq,
      Function.update_of_ne (hmsgCoordinate_ne_prfCoordinate sk r0 msg c)]
  have hstep_le (f : FinHash) :
      ENNReal.ofReal (r ^ hmsgGrindStepsF (extend ∅ (Function.update f (prfCoordinate sk msg) v)) r0 msg) ≤
      ENNReal.ofReal r + ∑ k : Fin (HMSG_GRIND_MAX - 1),
        (if (∀ i : Fin (k.val + 1), badPow (f (hmsgCoordinate r0 msg ⟨i.val, by omega⟩)))
          then (1 : ENNReal) else 0) * ENNReal.ofReal ((r - 1) * r ^ (k.val + 1)) := by
    set m := hmsgGrindStepsF (extend ∅ (Function.update f (prfCoordinate sk msg) v)) r0 msg
    obtain ⟨hm1, hmle⟩ := hmsg_steps_bounds (extend ∅ (Function.update f (prfCoordinate sk msg) v)) r0 msg
    rw [rpow_telescope r m hm1,
      ENNReal.ofReal_add hr_nonneg
        (Finset.sum_nonneg fun k _ => mul_nonneg (sub_nonneg.mpr hr_ge) (pow_nonneg hr_nonneg _)),
      ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (sub_nonneg.mpr hr_ge) (pow_nonneg hr_nonneg _))]
    apply add_le_add le_rfl
    have hsum_fin :
        ∑ k ∈ Finset.range (m - 1), ENNReal.ofReal ((r - 1) * r ^ (k + 1)) =
        ∑ k : Fin (HMSG_GRIND_MAX - 1),
          if k.val + 1 < m then ENNReal.ofReal ((r - 1) * r ^ (k.val + 1)) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => if k + 1 < m then ENNReal.ofReal ((r - 1) * r ^ (k + 1)) else 0)
        (HMSG_GRIND_MAX - 1)]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k
      simp only [Finset.mem_range, Finset.mem_filter]
      omega
    rw [hsum_fin]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k.val + 1 < m
    · rw [if_pos hk]
      have hbad : ∀ i : Fin (k.val + 1), badPow (f (hmsgCoordinate r0 msg ⟨i.val, by omega⟩)) := by
        intro i
        have hi := hmsg_steps_gt_imp_bad (extend ∅ (Function.update f (prfCoordinate sk msg) v)) r0 msg hk i.val i.isLt
        simpa only [hhmsg f ⟨i.val, by omega⟩, hmsgQuery] using hi
      rw [if_pos hbad, one_mul]
    · rw [if_neg hk]
      exact zero_le _
  have hexp_le :
      expectedValue drawTable (fun f =>
        ENNReal.ofReal (r ^ hmsgGrindStepsF (extend ∅ (Function.update f (prfCoordinate sk msg) v)) r0 msg)) ≤ 2 := by
    calc expectedValue drawTable (fun f =>
            ENNReal.ofReal (r ^ hmsgGrindStepsF (extend ∅ (Function.update f (prfCoordinate sk msg) v)) r0 msg))
        ≤ expectedValue drawTable (fun f =>
            ENNReal.ofReal r + ∑ k : Fin (HMSG_GRIND_MAX - 1),
              (if (∀ i : Fin (k.val + 1), badPow (f (hmsgCoordinate r0 msg ⟨i.val, by omega⟩)))
                then (1 : ENNReal) else 0) * ENNReal.ofReal ((r - 1) * r ^ (k.val + 1))) :=
          expectedValue_mono drawTable hstep_le
      _ = ENNReal.ofReal r + ∑ k : Fin (HMSG_GRIND_MAX - 1),
            Pr[fun f : FinHash => ∀ i : Fin (k.val + 1),
                badPow (f (hmsgCoordinate r0 msg ⟨i.val, by omega⟩)) | drawTable] *
              ENNReal.ofReal ((r - 1) * r ^ (k.val + 1)) := by
          rw [expectedValue_add, expectedValue_const drawTable_no_failure, expectedValue_finsetSum]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [expectedValue_mul_const, expectedValue_ite_one]
      _ = ENNReal.ofReal r + ∑ k : Fin (HMSG_GRIND_MAX - 1),
            ((65535 : ENNReal) / 65536) ^ (k.val + 1) * ENNReal.ofReal ((r - 1) * r ^ (k.val + 1)) := by
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hmsg_prefix_bad_prob r0 msg (k.val + 1) (by omega)]
      _ = ENNReal.ofReal (r + ∑ k ∈ Finset.range (HMSG_GRIND_MAX - 1),
            ((65535 : ℝ) / 65536) ^ (k + 1) * ((r - 1) * r ^ (k + 1))) := by
          rw [ENNReal.ofReal_add hr_nonneg
                (Finset.sum_nonneg fun k _ =>
                  mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hr_ge) (pow_nonneg hr_nonneg _))),
            ENNReal.ofReal_sum_of_nonneg (fun k _ =>
              mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hr_ge) (pow_nonneg hr_nonneg _))),
            ← Fin.sum_univ_eq_sum_range]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_div_of_pos (by positivity)]
          norm_num
      _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hmsg_geom_series_le_two
      _ = 2 := by norm_num
  have hgoal_eq :
      expectedValue drawTable (fun f =>
        (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) *
          ((3358711 + hmsgGrindStepsF (extend ∅ (Function.update f (prfCoordinate sk msg) v))
            (loNode (extend ∅ (Function.update f (prfCoordinate sk msg) v) (reqPrfMsg (skPrf sk) msg)))
            msg : Nat) : ℝ) / BUDGET_SIGN)) =
      expectedValue drawTable (fun f =>
        ENNReal.ofReal (r ^ hmsgGrindStepsF (extend ∅ (Function.update f (prfCoordinate sk msg) v)) r0 msg)) * cbase := by
    rw [← expectedValue_mul_const]
    congr 1; funext f
    rw [hprf f, hsplit_pow]
  rw [hgoal_eq]
  calc expectedValue drawTable (fun f =>
          ENNReal.ofReal (r ^ hmsgGrindStepsF (extend ∅ (Function.update f (prfCoordinate sk msg) v)) r0 msg)) * cbase
      ≤ 2 * cbase := mul_le_mul_right' hexp_le cbase
    _ = (2 : ENNReal) ^ ((1 : ℝ) + (COMPRESSION_TAIL_PARAMETER : ℝ) * (3358711 : ℝ) / BUDGET_SIGN) := by
        rw [ENNReal.rpow_add _ _ (by norm_num) (by norm_num), ENNReal.rpow_one]
    _ ≤ (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER := by
        rw [← ENNReal.rpow_natCast]
        apply ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
        unfold COMPRESSION_TAIL_PARAMETER BUDGET_SIGN
        norm_num

set_option linter.unusedVariables false in
/-- Keygen fits its budget deterministically; signing satisfies the geometric MGF tail bound. -/
theorem v1_compressionBudgets (href : V1OutputRefines) (hcomp : V1CompressionBounds)
    (hbnd : V1QueriesBounded) : Images.submission.CompressionBudgets := by
  intro sk program budget hb
  rw [expectation_bind]
  apply expectedValue_le_of_le
  intro msg
  let value : HonestResult → ENNReal := fun result =>
    (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) * (result.compressions program : ℝ) / budget)
  change expectedValue (withRandomOracle (Images.submission.honest sk msg)) value ≤ _
  rw [withRandomOracle]
  have he := eager _ (honest_bounded hbnd sk msg) ∅
  calc
    _ = expectedValue (drawTable >>= fun f =>
        pure (evalWithAnswerFn (extend ∅ f) (Images.submission.honest sk msg))) value := by
      simp only [expectedValue_def, probOutput_def, he]
    _ = expectedValue drawTable (fun f =>
        value (evalWithAnswerFn (extend ∅ f) (Images.submission.honest sk msg))) := by
      rw [expectation_bind]
      simp only [expectation_pure]
    _ ≤ _ := ?_
  cases program <;> simp only [Program.budget, Option.some.injEq, reduceCtorEq] at hb
  · subst budget
    apply expectedValue_le_of_le
    intro f
    exact moment_of_bound _ _ (by decide) (honest_keygen_budget hcomp (extend ∅ f) sk msg)
  · subst budget
    refine (expectedValue_mono fun f => ?_).trans (hmsg_mgf_bound sk msg)
    apply ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast honest_sign_budget hcomp (extend ∅ f) sk msg)
      (Nat.cast_nonneg _)

private theorem event_eq_of_law {α : Type} {p q : ProbComp α} (e : 𝒮[p] = 𝒮[q])
    (event : α → Prop) : Pr[event | p] = Pr[event | q] := by
  simp only [probEvent_def, e]

private def splitBits (n : Nat) : BitVec (n + n) ≃ BitVec n × BitVec n where
  toFun x := (x.extractLsb' 0 n, x.extractLsb' n n)
  invFun x := x.2 ++ x.1
  left_inv x := BitVec.extractLsb'_append_extractLsb'
  right_inv x := by
    apply Prod.ext
    · change (x.2 ++ x.1).extractLsb' 0 n = x.1
      rw [BitVec.extractLsb'_append_eq_of_add_le (by omega), BitVec.extractLsb'_eq_self]
    · change (x.2 ++ x.1).extractLsb' n n = x.2
      rw [BitVec.extractLsb'_append_eq_of_le (by omega), Nat.sub_self, BitVec.extractLsb'_eq_self]

private def splitAnswer : BitVec 256 ≃ Node × BitVec 128 :=
  (splitBits 128).trans (Equiv.prodCongr (splitBits 64) (Equiv.refl _))

private theorem uniform_low_node : 𝒮[loNode <$> ($ᵗ BitVec 256)] = 𝒮[$ᵗ Node] := by
  have hs := evalSPMF_map_bijective_uniform_cross (BitVec 256) splitAnswer splitAnswer.bijective
  have he : Prod.fst ∘ splitAnswer = loNode := by
    funext a
    apply Prod.ext
    · change (a.extractLsb' 0 128).extractLsb' 0 64 = a.extractLsb' 0 64
      exact BitVec.extractLsb'_extractLsb'_of_le (by decide)
    · change (a.extractLsb' 0 128).extractLsb' 64 64 = a.extractLsb' 64 64
      exact BitVec.extractLsb'_extractLsb'_of_le (by decide)
  calc
    _ = 𝒮[Prod.fst <$> (splitAnswer <$> ($ᵗ BitVec 256))] := by
      rw [Functor.map_map]
      change _ = 𝒮[(Prod.fst ∘ splitAnswer) <$> ($ᵗ BitVec 256)]
      rw [he]
    _ = 𝒮[Prod.fst <$> ($ᵗ (Node × BitVec 128))] := by
      have hm := congrArg (fun d => Prod.fst <$> d) hs
      simpa only [evalSPMF_map] using hm
    _ = _ := evalSPMF_map_fst_uniformSample_prod

private theorem card_bits (n : Nat) : Fintype.card (BitVec n) = 2 ^ n := by
  let e : BitVec n ≃ Fin (2 ^ n) := ⟨BitVec.toFin, BitVec.ofFin, by intro x; rfl, by intro x; rfl⟩
  rw [Fintype.card_congr e, Fintype.card_fin]

private theorem cast_div_pow (a b k : Nat) :
    ((a : ENNReal) / (b : ENNReal)) ^ k = (↑(a ^ k) : ENNReal) / ↑(b ^ k) := by
  simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow, Nat.cast_pow]

private theorem fraction_le (a b c d : Nat) (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a * d ≤ c * b) : (a : ENNReal) / b ≤ (c : ENNReal) / d := by
  have hb' : (b : ENNReal) ≠ 0 := by exact_mod_cast hb
  have hd' : (d : ENNReal) ≠ 0 := by exact_mod_cast hd
  rw [ENNReal.div_le_iff hb' (by simp), ← ENNReal.mul_div_right_comm,
    ENNReal.le_div_iff_mul_le (.inl hd') (.inl (by simp))]
  exact_mod_cast h

private abbrev badNode (d : Node) : Prop := digitSum d.1 d.2 ≠ TARGET_SUM
private def badAnswer (a : BitVec 256) : Prop := badNode (loNode a)

private theorem card_filter_not {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p]
    {total good : Nat} (htotal : Fintype.card α = total) (hgood : (Finset.univ.filter p).card = good) :
    (Finset.univ.filter (fun a => ¬p a)).card = total - good := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α)) p
  rw [Finset.card_univ, htotal, hgood] at h
  omega

private theorem bad_rate :
    Pr[badAnswer | ($ᵗ BitVec 256)] ≤ (9954 : ENNReal) / 10000 := by
  have hc : Fintype.card Node = 2 ^ 128 := by rw [Fintype.card_prod, card_bits]; decide
  have hb := card_filter_not (fun d : Node => digitSum d.1 d.2 = TARGET_SUM) hc card_good_digests
  change Pr[badNode ∘ loNode | ($ᵗ BitVec 256)] ≤ _
  rw [← probEvent_map, event_eq_of_law uniform_low_node, probEvent_uniformSample, hb, hc]
  exact fraction_le (2 ^ 128 - GOOD_DIGEST_COUNT) (2 ^ 128) 9954 10000
    (by decide) (by decide) (by decide)

private theorem uniform_all_bad (n : Nat) :
    Pr[fun f : Fin n → BitVec 256 => ∀ i, badAnswer (f i) | ($ᵗ (Fin n → BitVec 256))] =
      Pr[badAnswer | ($ᵗ BitVec 256)] ^ n := by
  classical
  let e : {f : Fin n → BitVec 256 // ∀ i, badAnswer (f i)} ≃
      (Fin n → {a : BitVec 256 // badAnswer a}) :=
    ⟨fun f i => ⟨f.val i, f.property i⟩, fun g => ⟨fun i => (g i).val, fun i => (g i).property⟩,
      by intro _; rfl, by intro _; rfl⟩
  simp only [probEvent_uniformSample, ← Fintype.card_subtype]
  rw [Fintype.card_congr e, Fintype.card_pi_const, Fintype.card_pi_const, cast_div_pow]

/-- Include every child root and every address, so the bound is uniform in how
the signer computes those values from the same oracle. -/
private abbrev GrindPosition := Fin 5 × Fin 256 × BitVec 64 × Node

private def grindQuery (p : GrindPosition) (ctr : Fin 65536) : Query :=
  reqWotsGrind p.1.val p.2.1.val ctr.val p.2.2.1 p.2.2.2

private def grindCoordinate (p : GrindPosition) (ctr : Fin 65536) : BoundedQuery :=
  bounded (grindQuery p ctr) (by change 0 < 6; decide)

private theorem grindCoordinate_injective (p : GrindPosition) :
    Function.Injective (grindCoordinate p) := by
  intro i j he
  have hword := congrArg (fun b : BoundedQuery => word0Of ⟨b.1.val, b.2⟩) he
  change word0Of (grindQuery p i) = word0Of (grindQuery p j) at hword
  simp only [grindQuery, reqWotsGrind, word0Of_qBlock1] at hword
  have hn := congrArg BitVec.toNat hword
  have hi := i.isLt
  have hj := j.isLt
  simp only [w0Hdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hn
  apply Fin.ext
  omega

private def grindFails (h : Hash) (p : GrindPosition) : Prop :=
  grindCtrF h p.1.val p.2.1.val p.2.2.1 p.2.2.2 = none

private theorem grindFails_iff (f : FinHash) (p : GrindPosition) :
    grindFails (extend ∅ f) p ↔ ∀ i, badAnswer (f (grindCoordinate p i)) := by
  rw [grindFails, grindCtrF_none_iff]
  have ha (i : Fin 65536) :
      extend ∅ f (grindQuery p i) = f (grindCoordinate p i) := by
    have hq : (grindQuery p i).1 < 6 := by change 0 < 6; decide
    simp [extend, grindCoordinate, hq]
  constructor
  · intro hn i
    rw [← ha i]
    exact hn i.val i.isLt
  · intro hn i hi
    have ht := hn ⟨i, hi⟩
    rw [← ha ⟨i, hi⟩] at ht
    exact ht

private theorem grind_tail :
    ((9954 : ENNReal) / 10000) ^ (65536 : Nat) ≤ 1 / (2 : ENNReal) ^ (384 : Nat) := by
  have h₁ : ((9954 : ENNReal) / 10000) ^ (16 : Nat) ≤ 93 / 100 := by
    rw [show ((9954 : ENNReal) / 10000) ^ (16 : Nat) =
        (↑(9954 ^ 16 : Nat) : ENNReal) / ↑(10000 ^ 16 : Nat) from cast_div_pow 9954 10000 16]
    exact fraction_le (9954 ^ 16) (10000 ^ 16) 93 100 (by decide) (by decide) (by decide)
  have h₂ : ((93 : ENNReal) / 100) ^ (32 : Nat) ≤ 1 / 8 := by
    rw [show ((93 : ENNReal) / 100) ^ (32 : Nat) =
        (↑(93 ^ 32 : Nat) : ENNReal) / ↑(100 ^ 32 : Nat) from cast_div_pow 93 100 32]
    simpa only [Nat.cast_one, Nat.cast_ofNat] using
      fraction_le (93 ^ 32) (100 ^ 32) 1 8 (by decide) (by decide) (by decide)
  have h₃ : ((9954 : ENNReal) / 10000) ^ (512 : Nat) ≤ 1 / 8 := by
    rw [show (512 : Nat) = 16 * 32 by decide, pow_mul]
    exact (pow_le_pow_left' h₁ 32).trans h₂
  rw [show (65536 : Nat) = 512 * 128 by decide, pow_mul]
  calc
    _ ≤ ((1 : ENNReal) / 8) ^ (128 : Nat) := pow_le_pow_left' h₃ _
    _ = _ := by
      rw [one_div, ← ENNReal.inv_pow, show (8 : ENNReal) = 2 ^ (3 : Nat) by norm_num,
        ← pow_mul, one_div]

private theorem position_failure (p : GrindPosition) :
    Pr[fun f => grindFails (extend ∅ f) p | drawTable] ≤ 1 / (2 : ENNReal) ^ (384 : Nat) := by
  classical
  have hlaw : 𝒮[(fun f => f ∘ grindCoordinate p) <$> drawTable] =
      𝒮[$ᵗ (Fin 65536 → BitVec 256)] := by
    rw [map_eq_bind_pure_comp]
    unfold drawTable
    exact @evalSPMF_uniformSample_map_comp_injective (Fin 65536) BoundedQuery (BitVec 256)
      _ _ _ _ _ _ tableSampler _ (grindCoordinate_injective p)
  simp_rw [grindFails_iff]
  change Pr[(fun g : Fin 65536 → BitVec 256 => ∀ i, badAnswer (g i)) ∘
    (fun f => f ∘ grindCoordinate p) | drawTable] ≤ _
  rw [← probEvent_map, event_eq_of_law hlaw, uniform_all_bad]
  exact (pow_le_pow_left' bad_rate _).trans grind_tail

private theorem cast_le_two_pow {m n : Nat} (h : m ≤ 2 ^ n) :
    (↑m : ENNReal) ≤ 2 ^ n := by exact_mod_cast h

private theorem any_grind_failure :
    Pr[fun f => ∃ p, grindFails (extend ∅ f) p | drawTable] ≤ 1 / (2 : ENNReal) ^ (181 : Nat) := by
  classical
  have hu := probEvent_exists_finset_le_sum (Finset.univ : Finset GrindPosition)
    drawTable (fun p f => grindFails (extend ∅ f) p)
  simp only [Finset.mem_univ, true_and] at hu
  have hc : Fintype.card GrindPosition ≤ 2 ^ 203 := by
    simp only [GrindPosition, Node, Fintype.card_prod, Fintype.card_fin, card_bits]
    decide
  refine hu.trans ((Finset.sum_le_sum (fun p _ => position_failure p)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  calc
    _ ≤ (2 : ENNReal) ^ (203 : Nat) * (1 / (2 : ENNReal) ^ (384 : Nat)) :=
      mul_le_mul_left (cast_le_two_pow hc) _
    _ ≤ 1 / (2 : ENNReal) ^ (181 : Nat) := by
      rw [← mul_div_assoc, mul_one]
      rw [ENNReal.div_le_iff (by positivity) (by finiteness), ← ENNReal.mul_div_right_comm,
        ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness)), one_mul, ← pow_add]
      exact pow_right_mono₀ (by norm_num) (by decide)

private def hmsgFails (h : Hash) (sk : SecretKey) (msg : Message) : Prop :=
  grindHMsgF h (loNode (h (reqPrfMsg (skPrf sk) msg))) msg = none

private theorem hmsg_tail :
    ((65535 : ENNReal) / 65536) ^ HMSG_GRIND_MAX ≤ 1 / (2 : ENNReal) ^ (385 : Nat) := by
  have hreal : ((65535 : ℝ) / 65536) ^ HMSG_GRIND_MAX ≤ 1 / (2 : ℝ) ^ (385 : Nat) := by
    have h1 : (65535 : ℝ) / 65536 ≤ Real.exp (-1 / 65536) := by
      have := Real.add_one_le_exp (-1 / 65536 : ℝ)
      linarith
    have h2 : ((65535 : ℝ) / 65536) ^ HMSG_GRIND_MAX ≤ Real.exp (-272) := by
      calc ((65535 : ℝ) / 65536) ^ HMSG_GRIND_MAX
          ≤ (Real.exp (-1 / 65536)) ^ HMSG_GRIND_MAX :=
            pow_le_pow_left₀ (by norm_num) h1 _
        _ = Real.exp ((HMSG_GRIND_MAX : ℝ) * (-1 / 65536)) := by
            rw [← Real.exp_nat_mul]
        _ = Real.exp (-272) := by
            congr 1; unfold HMSG_GRIND_MAX; push_cast; ring
    have he : (65 : ℝ) / 24 ≤ Real.exp 1 := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have hpow7 : (2 : ℝ) ^ (10 : Nat) ≤ ((65 : ℝ) / 24) ^ (7 : Nat) := by norm_num
    have hpow6 : (2 : ℝ) ^ (8 : Nat) ≤ ((65 : ℝ) / 24) ^ (6 : Nat) := by norm_num
    have h3 : (2 : ℝ) ^ (385 : Nat) ≤ Real.exp 272 := by
      calc (2 : ℝ) ^ (385 : Nat)
          ≤ (2 : ℝ) ^ (388 : Nat) := pow_le_pow_right₀ (by norm_num) (by decide)
        _ = ((2 : ℝ) ^ (10 : Nat)) ^ (38 : Nat) * (2 : ℝ) ^ (8 : Nat) := by ring
        _ ≤ (((65 : ℝ) / 24) ^ (7 : Nat)) ^ (38 : Nat) * ((65 : ℝ) / 24) ^ (6 : Nat) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hpow7 38) hpow6 (by positivity) (by positivity)
        _ = ((65 : ℝ) / 24) ^ (272 : Nat) := by ring
        _ ≤ (Real.exp 1) ^ (272 : Nat) := pow_le_pow_left₀ (by positivity) he 272
        _ = Real.exp 272 := by rw [← Real.exp_nat_mul]; norm_num
    calc ((65535 : ℝ) / 65536) ^ HMSG_GRIND_MAX
        ≤ Real.exp (-272) := h2
      _ = (Real.exp 272)⁻¹ := Real.exp_neg 272
      _ ≤ ((2 : ℝ) ^ (385 : Nat))⁻¹ := inv_anti₀ (by positivity) h3
      _ = 1 / (2 : ℝ) ^ (385 : Nat) := one_div _
  have hcast := ENNReal.ofReal_le_ofReal hreal
  have hlhs : ENNReal.ofReal (((65535 : ℝ) / 65536) ^ HMSG_GRIND_MAX) =
      ((65535 : ENNReal) / 65536) ^ HMSG_GRIND_MAX := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by positivity)]
    norm_num
  have hrhs : ENNReal.ofReal (1 / (2 : ℝ) ^ (385 : Nat)) = 1 / (2 : ENNReal) ^ (385 : Nat) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_pow (by positivity)]
    norm_num
  rwa [hlhs, hrhs] at hcast

/-- For a fixed `sk` and `msg`, the `HMSG_GRIND_MAX = 272 * 65536` queries `reqHMsg (randStep rand0 c) msg`
are distinct (tag 3) and independent of `rand0` (tag 2), so failure probability is
`((65535 : ENNReal) / 65536) ^ (272 * 65536) ≤ 1 / 2 ^ 385`. -/
private theorem hmsg_position_failure (sk : SecretKey) (msg : Message) :
    Pr[fun f => hmsgFails (extend ∅ f) sk msg | drawTable] ≤ 1 / (2 : ENNReal) ^ (385 : Nat) := by
  classical
  have hres := drawTable_resample (prfCoordinate sk msg)
  rw [event_eq_of_law hres, ← expectedValue_ite_one, expectation_bind]
  apply expectedValue_le_of_le
  intro v
  rw [expectation_bind]
  simp only [expectation_pure, expectedValue_ite_one]
  set r0 : Node := loNode v
  have hiff (f : FinHash) :
      hmsgFails (extend ∅ (Function.update f (prfCoordinate sk msg) v)) sk msg ↔
      ∀ c : Fin HMSG_GRIND_MAX, badPow (f (hmsgCoordinate r0 msg c)) := by
    have hprf : extend ∅ (Function.update f (prfCoordinate sk msg) v) (reqPrfMsg (skPrf sk) msg) = v := by
      have hq : (reqPrfMsg (skPrf sk) msg).1 < 6 := by change 0 < 6; decide
      simp [extend, prfCoordinate, hq]
    have hhmsg (c : Fin HMSG_GRIND_MAX) :
        extend ∅ (Function.update f (prfCoordinate sk msg) v) (hmsgQuery r0 msg c) =
        f (hmsgCoordinate r0 msg c) := by
      have hq : (hmsgQuery r0 msg c).1 < 6 := by change 0 < 6; decide
      simp [extend, hmsgCoordinate, hq,
        Function.update_of_ne (hmsgCoordinate_ne_prfCoordinate sk r0 msg c)]
    rw [hmsgFails, hprf, grindHMsgF_none_iff]
    constructor
    · intro hall c
      have hc := hall c.val c.isLt
      simpa only [hhmsg c, hmsgQuery] using hc
    · intro hall c hc
      have h := hall ⟨c, hc⟩
      simpa only [hhmsg ⟨c, hc⟩, hmsgQuery] using h
  simp_rw [hiff]
  have hprob := hmsg_prefix_bad_prob r0 msg HMSG_GRIND_MAX le_rfl
  exact (le_of_eq hprob).trans hmsg_tail

private theorem any_hmsg_failure (sk : SecretKey) :
    Pr[fun f => ∃ msg, hmsgFails (extend ∅ f) sk msg | drawTable] ≤ 1 / (2 : ENNReal) ^ (129 : Nat) := by
  classical
  have hu := probEvent_exists_finset_le_sum (Finset.univ : Finset Message)
    drawTable (fun msg f => hmsgFails (extend ∅ f) sk msg)
  simp only [Finset.mem_univ, true_and] at hu
  have hc : Fintype.card Message ≤ 2 ^ 256 := by
    rw [card_bits]
  refine hu.trans ((Finset.sum_le_sum (fun msg _ => hmsg_position_failure sk msg)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  calc
    _ ≤ (2 : ENNReal) ^ (256 : Nat) * (1 / (2 : ENNReal) ^ (385 : Nat)) :=
      mul_le_mul_left (cast_le_two_pow hc) _
    _ ≤ 1 / (2 : ENNReal) ^ (129 : Nat) := by
      rw [← mul_div_assoc, mul_one]
      rw [ENNReal.div_le_iff (by positivity) (by finiteness), ← ENNReal.mul_div_right_comm,
        ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness)), one_mul, ← pow_add]
      exact pow_right_mono₀ (by norm_num) (by decide)

attribute [local irreducible] grindCtrF grindHMsgF forsRootF xmssRootF

private theorem sign_succeeds (h : Hash) (sk : SecretKey) (msg : Message)
    (goodWots : ∀ p, ¬grindFails h p) (goodHmsg : ¬hmsgFails h sk msg) :
    ∃ s, v1SignStructF h sk msg = some s := by
  let rand0 := loNode (h (reqPrfMsg (skPrf sk) msg))
  have hhm : ∃ res, grindHMsgF h rand0 msg = some res := by
    change grindHMsgF h rand0 msg ≠ none at goodHmsg
    cases e : grindHMsgF h rand0 msg with
    | none => exact (goodHmsg e).elim
    | some res => exact ⟨res, rfl⟩
  obtain ⟨⟨hmCtr, rand, dig⟩, hhm_eq⟩ := hhm
  let treeIdx := (parseDigest dig).1
  let layerTree : Fin 5 → BitVec 64 := fun l => treeIdx >>> (8 * (l.val + 1))
  let layerLeaf : Fin 5 → Nat := fun l => ((treeIdx >>> (8 * l.val)) &&& 255#64).toNat
  let childOf : Fin 5 → Node := fun l =>
    if l.val = 0 then forsRootF h sk treeIdx
    else xmssRootF h sk (l.val - 1) (treeIdx >>> (8 * l.val))
  have leaf_lt (l : Fin 5) : layerLeaf l < 256 := by
    dsimp only [layerLeaf, BitVec.toNat_and]
    exact Nat.and_lt_two_pow _ (by decide : (255#64).toNat < 2 ^ 8)
  have go (l : Fin 5) :
      ∃ g, grindCtrF h l.val (layerLeaf l) (layerTree l) (childOf l) = some g := by
    have hn := goodWots (l, ⟨layerLeaf l, leaf_lt l⟩, layerTree l, childOf l)
    change grindCtrF h l.val (layerLeaf l) (layerTree l) (childOf l) ≠ none at hn
    cases e : grindCtrF h l.val (layerLeaf l) (layerTree l) (childOf l) with
    | none => exact (hn e).elim
    | some g => exact ⟨g, rfl⟩
  obtain ⟨g0, h0⟩ := go 0
  obtain ⟨g1, h1⟩ := go 1
  obtain ⟨g2, h2⟩ := go 2
  obtain ⟨g3, h3⟩ := go 3
  obtain ⟨g4, h4⟩ := go 4
  change grindCtrF h 0 (layerLeaf 0) (layerTree 0) (childOf 0) = some g0 at h0
  change grindCtrF h 1 (layerLeaf 1) (layerTree 1) (childOf 1) = some g1 at h1
  change grindCtrF h 2 (layerLeaf 2) (layerTree 2) (childOf 2) = some g2 at h2
  change grindCtrF h 3 (layerLeaf 3) (layerTree 3) (childOf 3) = some g3 at h3
  change grindCtrF h 4 (layerLeaf 4) (layerTree 4) (childOf 4) = some g4 at h4
  dsimp only [layerLeaf, layerTree, childOf, treeIdx] at h0 h1 h2 h3 h4
  unfold v1SignStructF
  dsimp only
  change (grindHMsgF h rand0 msg >>= _) = _
  rw [hhm_eq]
  dsimp only [Bind.bind, Option.bind]
  rw [h0, h1, h2, h3, h4]
  exact ⟨_, rfl⟩

theorem v1_completeness (href : V1OutputRefines) (hbnd : V1QueriesBounded) :
    Images.submission.Completeness := by
  intro sk
  let run := Images.submission.everyMessageSucceeds sk
  let check : FinHash → Bool := fun f => evalWithAnswerFn (extend ∅ f) run
  have hlaw : 𝒮[withRandomOracle run] = 𝒮[check <$> drawTable] := by
    rw [withRandomOracle, map_eq_bind_pure_comp]
    exact eager run (every_message_bounded hbnd sk) ∅
  change 1 - FAILURE ≤ Pr[= true | withRandomOracle run]
  rw [← probEvent_eq_eq_probOutput, event_eq_of_law hlaw, probEvent_map]
  apply probEvent_one_sub_le_of_compl_le drawTable_no_failure
  have hunion :
      Pr[fun f => (∃ p, grindFails (extend ∅ f) p) ∨ (∃ msg, hmsgFails (extend ∅ f) sk msg) | drawTable] ≤
        FAILURE := by
    calc _ ≤ Pr[fun f => ∃ p, grindFails (extend ∅ f) p | drawTable] +
             Pr[fun f => ∃ msg, hmsgFails (extend ∅ f) sk msg | drawTable] :=
          probEvent_or_le _ _ _
      _ ≤ 1 / (2 : ENNReal) ^ (181 : Nat) + 1 / (2 : ENNReal) ^ (129 : Nat) :=
          add_le_add any_grind_failure (any_hmsg_failure sk)
      _ ≤ FAILURE := by
          rw [FAILURE]
          -- `1 / 2^181 + 1 / 2^129 ≤ 1 / 2^129 + 1 / 2^129 = 1 / 2^128`
          have h181 : (1 : ENNReal) / (2 : ENNReal) ^ (181 : Nat) ≤ 1 / (2 : ENNReal) ^ (129 : Nat) := by
            rw [one_div, one_div]
            exact ENNReal.inv_le_inv.mpr (pow_right_mono₀ (by norm_num) (by decide))
          calc _ ≤ 1 / (2 : ENNReal) ^ (129 : Nat) + 1 / (2 : ENNReal) ^ (129 : Nat) :=
                add_le_add_right h181 _
            _ = 1 / (2 : ENNReal) ^ (128 : Nat) := by
                rw [← two_mul, mul_one_div, show (129 : Nat) = 1 + 128 by decide, pow_add, pow_one,
                  ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
  refine (probEvent_mono
    (q := fun f => (∃ p, grindFails (extend ∅ f) p) ∨ (∃ msg, hmsgFails (extend ∅ f) sk msg)) ?_).trans hunion
  intro f _ hfail
  by_contra hn
  push_neg at hn
  apply hfail
  apply all_messages_success sk
  intro msg
  obtain ⟨s, hs⟩ := sign_succeeds (extend ∅ f) sk msg hn.1 (hn.2 msg)
  exact honest_success href _ sk msg s hs

end ShrincsGolfCandidate.V1.Budgets
