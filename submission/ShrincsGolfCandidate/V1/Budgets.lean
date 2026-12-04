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
  (∀ h sk, (evalWithAnswerFn h (Images.submission.run .keygen sk)).compressions ≤ 376063) ∧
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

private theorem sign_bound (h : Hash) (sk : SecretKey) (msg : Message) :
    signCompBoundF h sk msg ≤ BUDGET_SIGN := by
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
  apply (Nat.add_le_add_left (Finset.sum_le_sum (g := fun _ => 65536)
    (fun l _ => steps _ _ _ _)) _).trans
  norm_num [BUDGET_SIGN]

private theorem honest_budget (hcomp : V1CompressionBounds) (h : Hash)
    (sk : SecretKey) (msg : Message) (program : Program) (budget : Nat)
    (hb : program.budget = some budget) :
    (evalWithAnswerFn h (Images.submission.honest sk msg)).compressions program ≤ budget := by
  cases program <;> simp only [Program.budget, Option.some.injEq, reduceCtorEq] at hb
  · subst budget
    simp only [Submission.honest, evalWithAnswerFn_bind]
    split
    · simp only [evalWithAnswerFn_bind]
      split <;> simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure,
        Function.update_apply, reduceCtorEq, ↓reduceIte]
      all_goals exact (hcomp.1 h sk).trans (by decide)
    · simp only [evalWithAnswerFn_pure, Function.update_self]
      exact (hcomp.1 h sk).trans (by decide)
  · subst budget
    simp only [Submission.honest, evalWithAnswerFn_bind]
    split
    · simp only [evalWithAnswerFn_bind]
      split <;> simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure,
        Function.update_apply, reduceCtorEq, ↓reduceIte]
      all_goals exact (hcomp.2 h sk msg).trans (sign_bound h sk msg)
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

set_option linter.unusedVariables false in
/-- The worst-case capped grind cost fits the signing budget for every hash. -/
theorem v1_compressionBudgets (href : V1OutputRefines) (hcomp : V1CompressionBounds)
    (hbnd : V1QueriesBounded) : Images.submission.CompressionBudgets := by
  intro sk program budget hb
  have positive : 0 < budget := by
    cases program <;> simp only [Program.budget, Option.some.injEq, reduceCtorEq] at hb
    · subst budget; decide
    · subst budget; decide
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
    _ ≤ _ := ?_
  rw [expectation_bind]
  apply expectedValue_le_of_le
  intro f
  rw [expectation_pure]
  exact moment_of_bound _ _ positive (honest_budget hcomp (extend ∅ f) sk msg program budget hb)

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
    Pr[badAnswer | ($ᵗ BitVec 256)] ≤ (9959 : ENNReal) / 10000 := by
  have hc : Fintype.card Node = 2 ^ 128 := by rw [Fintype.card_prod, card_bits]; decide
  have hb := card_filter_not (fun d : Node => digitSum d.1 d.2 = TARGET_SUM) hc card_good_digests
  change Pr[badNode ∘ loNode | ($ᵗ BitVec 256)] ≤ _
  rw [← probEvent_map, event_eq_of_law uniform_low_node, probEvent_uniformSample, hb, hc]
  exact fraction_le (2 ^ 128 - GOOD_DIGEST_COUNT) (2 ^ 128) 9959 10000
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
    ((9959 : ENNReal) / 10000) ^ (65536 : Nat) ≤ 1 / (2 : ENNReal) ^ (384 : Nat) := by
  have h₁ : ((9959 : ENNReal) / 10000) ^ (16 : Nat) ≤ 937 / 1000 := by
    rw [show ((9959 : ENNReal) / 10000) ^ (16 : Nat) =
        (↑(9959 ^ 16 : Nat) : ENNReal) / ↑(10000 ^ 16 : Nat) from cast_div_pow 9959 10000 16]
    exact fraction_le (9959 ^ 16) (10000 ^ 16) 937 1000 (by decide) (by decide) (by decide)
  have h₂ : ((937 : ENNReal) / 1000) ^ (32 : Nat) ≤ 1 / 8 := by
    rw [show ((937 : ENNReal) / 1000) ^ (32 : Nat) =
        (↑(937 ^ 32 : Nat) : ENNReal) / ↑(1000 ^ 32 : Nat) from cast_div_pow 937 1000 32]
    simpa only [Nat.cast_one, Nat.cast_ofNat] using
      fraction_le (937 ^ 32) (1000 ^ 32) 1 8 (by decide) (by decide) (by decide)
  have h₃ : ((9959 : ENNReal) / 10000) ^ (512 : Nat) ≤ 1 / 8 := by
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
    Pr[fun f => ∃ p, grindFails (extend ∅ f) p | drawTable] ≤ FAILURE := by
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
    _ ≤ FAILURE := by
      rw [← mul_div_assoc, mul_one, FAILURE]
      rw [ENNReal.div_le_iff (by positivity) (by finiteness), ← ENNReal.mul_div_right_comm,
        ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness)), one_mul, ← pow_add]
      exact pow_right_mono₀ (by norm_num) (by decide)

attribute [local irreducible] grindCtrF forsRootF xmssRootF

private theorem sign_succeeds (h : Hash) (sk : SecretKey) (msg : Message)
    (good : ∀ p, ¬grindFails h p) : ∃ s, v1SignStructF h sk msg = some s := by
  let rand := loNode (h (reqPrfMsg (skPrf sk) msg))
  let dig := h (reqHMsg rand msg)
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
    have hn := good (l, ⟨layerLeaf l, leaf_lt l⟩, layerTree l, childOf l)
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
  dsimp only [layerLeaf, layerTree, childOf, treeIdx, dig, rand] at h0 h1 h2 h3 h4
  unfold v1SignStructF
  dsimp only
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
  refine (probEvent_mono (q := fun f => ∃ p, grindFails (extend ∅ f) p) ?_).trans any_grind_failure
  intro f _ hfail
  by_contra hn
  have good (p : GrindPosition) : ¬grindFails (extend ∅ f) p := fun hp => hn ⟨p, hp⟩
  apply hfail
  apply all_messages_success sk
  intro msg
  obtain ⟨s, hs⟩ := sign_succeeds (extend ∅ f) sk msg good
  exact honest_success href _ sk msg s hs

end ShrincsGolfCandidate.V1.Budgets
