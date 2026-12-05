import ShrincsGolf
import ShrincsGolfCandidate.V3.Images
import ShrincsGolfCandidate.V3.BgsCode
import ShrincsGolfCandidate.V3.Digits
import ShrincsGolfCandidate.V3.Requests
import ShrincsGolfCandidate.V3.WireCarry
import ShrincsGolfCandidate.V3.SpecCarryTop
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

namespace ShrincsGolfCandidate.V3.Budgets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open BgsCode Digits Requests Spec
open scoped ENNReal BigOperators

set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false
set_option backward.isDefEq.respectTransparency false

def V3OutputRefines : Prop :=
  (∀ h sk, (evalWithAnswerFn h (Images.submission.run .keygen sk)).output = some (Spec.v3KeygenF h sk)) ∧
  (∀ h sk msg, (evalWithAnswerFn h (Images.submission.run .sign (sk, msg))).output = (Spec.v3SignStructCF h sk msg).map Spec.encodeSigC) ∧
  (∀ h msg pk sig, (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).output =
    if Spec.v3VerifyStructCF h msg pk (Spec.decodeSigC sig) then some () else none)

def V3CompressionBounds : Prop :=
  (∀ h sk, (evalWithAnswerFn h (Images.submission.run .keygen sk)).compressions ≤ Spec.KEYGEN_COMPS) ∧
  (∀ h sk msg, (evalWithAnswerFn h (Images.submission.run .sign (sk, msg))).compressions ≤ Spec.signCompBoundCF h sk msg)

def V3QueriesBounded : Prop :=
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

private theorem honest_bounded (hbnd : V3QueriesBounded) (sk : SecretKey) (msg : Message) :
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

private theorem every_message_bounded (hbnd : V3QueriesBounded) (sk : SecretKey) :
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

private theorem honest_success (href : V3OutputRefines) (h : Hash)
    (sk : SecretKey) (msg : Message) (s : Sig) (hs : v3SignStructCF h sk msg = some s) :
    (evalWithAnswerFn h (Images.submission.honest sk msg)).success = true := by
  simp only [Submission.honest, evalWithAnswerFn_bind, href.1 h sk, href.2.1 h sk msg,
    hs, Option.map_some, evalWithAnswerFn_pure]
  rw [href.2.2, decodeSigC_encodeSigC s (v3SignStructCF_cleared h sk msg s hs), v3_correct_detC h sk msg s hs]
  rfl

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

private theorem event_eq_of_law {α : Type} {p q : ProbComp α} (e : 𝒮[p] = 𝒮[q])
    (event : α → Prop) : Pr[event | p] = Pr[event | q] := by
  simp only [probEvent_def, e]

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


private theorem expectation_eq_of_law {α : Type} {p q : ProbComp α}
    (e : 𝒮[p] = 𝒮[q]) (value : α → ENNReal) :
    expectedValue p value = expectedValue q value := by
  simp only [expectedValue_def, probOutput_def, e]

/-- Independently sampled components have the law of a uniform pair. -/
private theorem uniform_pair {A B : Type} [SampleableType A] [SampleableType B]
    [SampleableType (A × B)] :
    𝒮[(do let a ← $ᵗ A; let b ← $ᵗ B; pure (a, b))] = 𝒮[$ᵗ (A × B)] := by
  classical
  let : Fintype A := Fintype.ofFinite A
  let : Fintype B := Fintype.ofFinite B
  let : DecidableEq A := Classical.decEq A
  let : DecidableEq B := Classical.decEq B
  let : DecidableEq (A × B) := instDecidableEqProd
  apply evalSPMF_ext
  intro ⟨a, b⟩
  have inner (x : A) :
      Pr[= (a, b) | ($ᵗ B) >>= fun y => pure (x, y)] =
        if a = x then Pr[= b | ($ᵗ B)] else 0 := by
    rw [probOutput_bind_eq_tsum]
    simp only [probOutput_pure, Prod.mk.injEq]
    split_ifs with h
    · simp [h, mul_ite]
    · simp [h]
  rw [probOutput_bind_eq_tsum]
  simp only [inner, mul_ite, mul_zero, eq_comm (a := a), tsum_ite_eq, probOutput_uniformSample,
    Fintype.card_prod, Nat.cast_mul]
  exact (ENNReal.mul_inv (Or.inr (by finiteness)) (Or.inl (by finiteness))).symm

private theorem uniform_pair_equiv {A B C : Type} [Finite A] [Finite B]
    [SampleableType A] [SampleableType B] [SampleableType (A × B)] [SampleableType C]
    (e : A × B ≃ C) :
    𝒮[(do let a ← $ᵗ A; let b ← $ᵗ B; pure (e (a, b)))] = 𝒮[$ᵗ C] := by
  have h := congrArg (fun m => e <$> m) (uniform_pair (A := A) (B := B))
  rw [← evalSPMF_map, ← evalSPMF_map] at h
  exact (by simpa only [map_bind, map_pure] using h :
    𝒮[(do let a ← $ᵗ A; let b ← $ᵗ B; pure (e (a, b)))] =
      𝒮[e <$> ($ᵗ (A × B))]).trans
    (evalSPMF_map_bijective_uniform_cross _ e e.bijective)

private def asQuery (q : BoundedQuery) : Query := ⟨q.1.val, q.2⟩

private noncomputable def merge (p : Query → Prop) (f g : FinHash) : FinHash :=
  fun q => if @decide (p (asQuery q)) (Classical.propDecidable _) then f q else g q

private theorem merge_law (p : Query → Prop) :
    𝒮[(do let f ← drawTable; let g ← drawTable; pure (merge p f g))] = 𝒮[drawTable] := by
  classical
  let e : (FinHash × FinHash) ≃ (Bool × BoundedQuery → BitVec 256) :=
    ⟨fun fg bq => if bq.1 then fg.1 bq.2 else fg.2 bq.2,
      fun t => (fun q => t (true, q), fun q => t (false, q)),
      by intro fg; rfl, by intro t; funext ⟨b, q⟩; cases b <;> rfl⟩
  let coord : BoundedQuery → Bool × BoundedQuery :=
    fun q => (@decide (p (asQuery q)) (Classical.propDecidable _), q)
  have hc : Function.Injective coord := fun _ _ he => congrArg Prod.snd he
  let : SampleableType FinHash := tableSampler
  have hp := uniform_pair_equiv e
  have hm := congrArg (fun dist => (fun t => t ∘ coord) <$> dist) hp
  unfold drawTable
  calc
    _ = 𝒮[do let t ← $ᵗ (Bool × BoundedQuery → BitVec 256); pure (t ∘ coord)] := by
      rw [← evalSPMF_map, ← evalSPMF_map] at hm
      simp only [map_bind, map_pure] at hm
      rw [map_eq_bind_pure_comp] at hm
      exact hm
    _ = _ := evalSPMF_uniformSample_map_comp_injective hc

private theorem expectation_merge (p : Query → Prop) (v : FinHash → ENNReal) :
    expectedValue drawTable v =
      expectedValue drawTable (fun f => expectedValue drawTable (fun g => v (merge p f g))) := by
  rw [← expectation_eq_of_law (merge_law p) v, expectation_bind]
  congr 1
  funext f
  simp only [expectation_bind, expectation_pure]

private theorem event_merge (p : Query → Prop) (event : FinHash → Prop) (ε : ENNReal)
    (bound : ∀ f, Pr[fun g => event (merge p f g) | drawTable] ≤ ε) :
    Pr[event | drawTable] ≤ ε := by
  rw [← event_eq_of_law (merge_law p) event]
  apply probEvent_bind_le_of_forall_le
  intro f _
  change Pr[event | drawTable >>= pure ∘ merge p f] ≤ ε
  rw [← map_eq_bind_pure_comp, probEvent_map]
  exact bound f

private theorem answer_merge (p : Query → Prop) (f g : FinHash) (q : Query) :
    extend ∅ (merge p f g) q =
      if @decide (p q) (Classical.propDecidable _) then extend ∅ f q else extend ∅ g q := by
  by_cases hq : q.1 < 6
  · simp [extend, hq, merge, asQuery, bounded]
  · simp [extend, hq]

private def nonGrind (q : Query) : Prop :=
  tagOf q ≠ 3 ∧ ¬ (tagOf q = 0 ∧ kindOf q = 9)

private def hmsgDomain (q : Query) : Prop := tagOf q = 3

private def wotsDomain (l : Fin 4) (q : Query) : Prop :=
  tagOf q = 0 ∧ kindOf q = 9 ∧ (word0Of q).toNat / 256 % 16 = l.val

private theorem hmsgDomain_req (ctr : Nat) (r : Node) (msg : Message) :
    hmsgDomain (reqHMsg ctr r msg) := tagOf_reqHMsg ctr r msg

private theorem wotsHeader_toNat (l lf ctr : Nat) :
    (w0WotsDigest l lf ctr).toNat =
      36 + 2 ^ 8 * (l % 16) + 2 ^ 12 * (lf % 4096) + 2 ^ 24 * (ctr % 2 ^ 24) := by
  rw [w0WotsDigest, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h : 36 + 2 ^ 8 * (l % 16) + 2 ^ 12 * (lf % 4096) + 2 ^ 24 * (ctr % 2 ^ 24) < 2 ^ 48 := by
    omega
  exact h.trans_le (by decide)

private theorem wotsDomain_req (l : Fin 4) (lf ctr : Nat) (ta : BitVec 64) (cur : Node) :
    wotsDomain l (reqWotsDigest l.val lf ctr ta cur) := by
  refine ⟨tagOf_reqWotsDigest .., kindOf_reqWotsDigest .., ?_⟩
  simp only [reqWotsDigest, word0Of_qBlock1, wotsHeader_toNat]
  have hl := l.isLt
  omega

private theorem hmsg_ctr_injective (r : Node) (msg : Message) :
    Function.Injective (fun i : Fin (BGS_GM + 1) => reqHMsg i.val r msg) := by
  intro i j he
  have header (c : Nat) : (w0HMsg c).toNat = 3 + 2 ^ 8 * (c % 2 ^ 25) := by
    rw [w0HMsg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have h : 3 + 2 ^ 8 * (c % 2 ^ 25) < 2 ^ 33 := by omega
    exact h.trans_le (by decide)
  have hi : i.val < 2 ^ 25 := i.isLt
  have hj : j.val < 2 ^ 25 := j.isLt
  have h := congrArg (fun q => (word0Of q).toNat) he
  simp only [reqHMsg, word0Of_qBlock1, header, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
  exact Fin.ext (by omega)

private theorem wots_ctr_injective (l : Fin 4) (lf : Nat) (ta : BitVec 64) (cur : Node) :
    Function.Injective (fun i : Fin (htGm l + 1) => reqWotsDigest l.val lf i.val ta cur) := by
  intro i j he
  have hcap : htGm l + 1 ≤ 2 ^ 24 := by fin_cases l <;> decide
  have hi : i.val < 2 ^ 24 := i.isLt.trans_le hcap
  have hj : j.val < 2 ^ 24 := j.isLt.trans_le hcap
  have h := congrArg (fun q => (word0Of q).toNat) he
  simp only [reqWotsDigest, word0Of_qBlock1, wotsHeader_toNat,
    Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
  exact Fin.ext (by omega)

private theorem wots_not_hmsg {l : Fin 4} {q : Query} (h : wotsDomain l q) : ¬hmsgDomain q := by
  unfold hmsgDomain
  rw [h.1]
  decide

private theorem wots_disjoint {l m : Fin 4} {q : Query} (ne : l ≠ m)
    (h : wotsDomain l q) : ¬wotsDomain m q :=
  fun hm => ne (Fin.ext (h.2.2.symm.trans hm.2.2))

private def Agrees (h g : Hash) : Prop := ∀ q, nonGrind q → h q = g q

private theorem agrees_merge (f g : FinHash) : Agrees (extend ∅ (merge nonGrind f g)) (extend ∅ f) := by
  intro q hq
  simp [answer_merge, hq]

private theorem rand_congr {h g : Hash} (agree : Agrees h g) (sk : SecretKey) (msg : Message) :
    loNode (h (reqPrfMsg (skPrfOf sk) msg)) = loNode (g (reqPrfMsg (skPrfOf sk) msg)) := by
  rw [agree _ (by simp [nonGrind, tagOf_reqPrfMsg])]

section RootCongruence

variable {h g : Hash} (agree : Agrees h g)
include agree

private theorem bgsGuard_congr (ri ow lf : Nat) (ta : BitVec 64) (n : Node129) (start steps : Nat) :
    bgsGuardChainF h ri ow lf ta n start steps = bgsGuardChainF g ri ow lf ta n start steps := by
  induction steps generalizing n start with
  | zero => rfl
  | succ k ih =>
    simp only [bgsGuardChainF]
    rw [agree (reqBgsGuard ri ow lf start ta n) (by simp [nonGrind, tagOf_reqBgsGuard, kindOf_reqBgsGuard])]
    exact ih _ _

private theorem bgsEdge_congr (ri ow d idx : Nat) (ta : BitVec 64) (n : Node129) (start steps : Nat) :
    bgsEdgeChainF h ri ow d idx ta n start steps = bgsEdgeChainF g ri ow d idx ta n start steps := by
  induction steps generalizing n start with
  | zero => rfl
  | succ k ih =>
    simp only [bgsEdgeChainF]
    rw [agree (reqBgsEdge ri ow d idx start ta n) (by simp [nonGrind, tagOf_reqBgsEdge, kindOf_reqBgsEdge])]
    exact ih _ _

private theorem bgsSkLeaf_congr (sk : Node) (ta : BitVec 64) (ri ow lf : Nat) :
    bgsSkLeafF h sk ta ri ow lf = bgsSkLeafF g sk ta ri ow lf := by
  unfold bgsSkLeafF
  rw [agree _ (by simp [nonGrind, tagOf_reqPrfBgs])]

private theorem bgsOwner_congr (sk : Node) (ta : BitVec 64) (ri ow : Nat)
    (nr ns : Nat → Node129) (roots : ∀ lf, nr lf = ns lf) (d idx : Nat) :
    bgsOwnerNodeF h sk ta ri ow nr d idx = bgsOwnerNodeF g sk ta ri ow ns d idx := by
  rw [bgsOwnerNodeF.eq_1 h, bgsOwnerNodeF.eq_1 g]
  dsimp only
  split_ifs with he hd
  · rw [bgsSkLeaf_congr agree, bgsGuard_congr agree, roots,
      agree _ (by simp [nonGrind, tagOf_reqBgsLeaf, kindOf_reqBgsLeaf])]
  · rw [bgsOwner_congr sk ta ri ow nr ns roots (d + 1) (2 * idx),
      bgsOwner_congr sk ta ri ow nr ns roots (d + 1) (2 * idx + 1),
      bgsEdge_congr agree, bgsEdge_congr agree,
      agree _ (by simp [nonGrind, tagOf_reqBgsMerge, kindOf_reqBgsMerge])]
  · rfl
termination_by bgsDepth ri - d
decreasing_by all_goals omega

private theorem bgsRound_congr (sk : Node) (ta : BitVec 64) (ri ow : Nat) :
    bgsRoundRootF h sk ta ri ow = bgsRoundRootF g sk ta ri ow := by
  rw [bgsRoundRootF_eq, bgsRoundRootF_eq]
  apply bgsOwner_congr agree
  intro lf
  unfold bgsNextRootsF
  split
  · exact bgsRound_congr sk ta (ri + 1) lf
  · rfl
termination_by 7 - ri

private theorem bgsTop_congr (sk : Node) (ta : BitVec 64) (lvl idx : Nat) :
    bgsTopNodeF h sk ta lvl idx = bgsTopNodeF g sk ta lvl idx := by
  fun_induction bgsTopNodeF h sk ta lvl idx with
  | case1 ow =>
    simpa only [bgsTopNodeF] using congrArg node129To128 (bgsRound_congr agree sk ta 0 ow)
  | case2 lvl p he hl _ _ ihl ihr =>
    rw [bgsTopNodeF.eq_2 _ _ _ _ _ he, if_pos hl]
    dsimp (config := { zetaDelta := true }) only
    rw [ihl, ihr, agree _ (by simp [nonGrind, tagOf_reqBgsTopMerge, kindOf_reqBgsTopMerge])]
  | case3 lvl p he hl =>
    rw [bgsTopNodeF.eq_2 _ _ _ _ _ he, if_neg hl]

private theorem wotsChain_congr (l : Fin 4) (lf ch : Nat) (ta : BitVec 64)
    (n : Node129) (start steps : Nat) :
    wotsChainF h l lf ch ta n start steps = wotsChainF g l lf ch ta n start steps := by
  induction steps generalizing n start with
  | zero => rfl
  | succ k ih =>
    simp only [wotsChainF]
    rw [agree (reqWotsStep l.val lf ch start ta n) (by simp [nonGrind, tagOf_reqWotsStep, kindOf_reqWotsStep])]
    exact ih _ _

private theorem wotsSk_congr (sk : Node) (l : Fin 4) (ta : BitVec 64) (lf ch : Nat) :
    wotsSkF h sk l ta lf ch = wotsSkF g sk l ta lf ch := by
  unfold wotsSkF
  rw [agree _ (by simp [nonGrind, tagOf_reqPrfWots])]

private theorem xmssNode_congr (sk : Node) (l : Fin 4) (ta : BitVec 64) (height idx : Nat) :
    xmssNodeF h sk l ta height idx = xmssNodeF g sk l ta height idx := by
  induction height generalizing idx with
  | zero =>
    have he : (fun c : Fin (htL l) =>
        wotsChainF h l idx c.val ta (wotsSkF h sk l ta idx c.val) 0 (htW l - 1)) =
        (fun c => wotsChainF g l idx c.val ta (wotsSkF g sk l ta idx c.val) 0 (htW l - 1)) := by
      funext c
      rw [wotsSk_congr agree, wotsChain_congr agree]
    simp only [xmssNodeF, wotsLeafRootF]
    rw [he, agree _ (by simp [nonGrind, tagOf_reqWotsCompress, kindOf_reqWotsCompress])]
  | succ n ih =>
    simp only [xmssNodeF]
    split
    · rw [ih, ih, agree _ (by simp [nonGrind, tagOf_reqXmssNode, kindOf_reqXmssNode])]
    · exact ih _

end RootCongruence

private def layerPositions (l : Fin 4) : Nat := 384 * 2 ^ (28 - layerShift l)

private def layerIndex (l : Fin 4) (t : Fin HT_TOTAL_TREES) : Fin (layerPositions l) :=
  ⟨t.val / 2 ^ layerShift l, by
    apply Nat.div_lt_of_lt_mul
    rw [layerPositions, Nat.mul_left_comm, ← pow_add,
      show layerShift l + (28 - layerShift l) = 28 by fin_cases l <;> decide]
    exact t.isLt⟩

private def layerLeaf (l : Fin 4) (t : Nat) : Nat := t % 2 ^ htH l
private def layerAddr (l : Fin 4) (t : Nat) : BitVec 64 := BitVec.ofNat 64 (t / 2 ^ htH l)

private def childRoot (h : Hash) (sk : Node) (l : Fin 4) (t : Nat) : Node :=
  match l with
  | ⟨0, _⟩ => bgsRootF h sk (BitVec.ofNat 64 t)
  | ⟨1, _⟩ => xmssRootF h sk 0 (BitVec.ofNat 64 t)
  | ⟨2, _⟩ => xmssRootF h sk 1 (BitVec.ofNat 64 t)
  | ⟨3, _⟩ => xmssRootF h sk 2 (BitVec.ofNat 64 t)

private theorem childRoot_congr {h g : Hash} (agree : Agrees h g) (sk : Node) (l : Fin 4) (t : Nat) :
    childRoot h sk l t = childRoot g sk l t := by
  fin_cases l
  · exact bgsTop_congr agree sk _ _ _
  all_goals exact xmssNode_congr agree sk _ _ _ _

private theorem layer_leaf_eq (l : Fin 4) (t : Fin HT_TOTAL_TREES) :
    htLeafIdx t.val l = layerLeaf l (layerIndex l t).val := rfl

private theorem layer_addr_eq (l : Fin 4) (t : Fin HT_TOTAL_TREES) :
    htTreeAddr t.val l = layerAddr l (layerIndex l t).val := by
  simp only [htTreeAddr, layerAddr, layerIndex, Nat.div_div_eq_div_mul, pow_add]


attribute [local irreducible] bgsRootF xmssRootF

private def trialCount : Option (Fin 4) → Nat
  | none => BGS_GM + 1
  | some l => htGm l + 1

private def Target : Option (Fin 4) → Type
  | none => Unit
  | some l => Fin (2 ^ htP l)

private def accepts : (k : Option (Fin 4)) → Target k → BitVec 256 → Bool
  | none, _ => hmsgAccept
  | some l, t => fun a => wotsAcceptC l (a.extractLsb' 0 64) (a.extractLsb' 64 64) t.val

private def grindDomain : Option (Fin 4) → Query → Prop
  | none => hmsgDomain
  | some l => wotsDomain l

private theorem grindDomain_not_nonGrind {k : Option (Fin 4)} {q : Query}
    (h : grindDomain k q) : ¬nonGrind q := by
  cases k with
  | none => exact fun hn => hn.1 h
  | some l => exact fun hn => hn.2 ⟨h.1, h.2.1⟩

private structure Search (k : Option (Fin 4)) where
  target : Target k
  query : Nat → Query
  bounded : ∀ i, (query i).1 < 6
  injective : Function.Injective (fun i : Fin (trialCount k) => query i.val)
  domain : ∀ i, grindDomain k (query i)

private def ftsSearch (r : Node) (msg : Message) : Search none where
  target := ()
  query i := reqHMsg i r msg
  bounded _ := by change 0 < 6; decide
  injective := hmsg_ctr_injective r msg
  domain i := hmsgDomain_req i r msg

private def wotsSearch (l : Fin 4) (lf : Nat) (ta : BitVec 64) (cur : Node) (t : Fin (2^htP l)) : Search (some l) where
  target := t
  query i := reqWotsDigest l.val lf i ta cur
  bounded _ := by change 0 < 6; decide
  injective := wots_ctr_injective l lf ta cur
  domain i := wotsDomain_req l lf i ta cur

private def ftsFor (h : Hash) (sk : SecretKey) (msg : Message) : Search none :=
  ftsSearch (loNode (h (reqPrfMsg (skPrfOf sk) msg))) msg

private def wotsFor (h : Hash) (sk : SecretKey) (l : Fin 4) (t : Fin (layerPositions l)) :
    Search (some l) :=
  wotsSearch l (layerLeaf l t.val) (layerAddr l t.val) (childRoot h (skSeedOf sk) l t.val)
    ⟨htTargetCF h (skSeedOf sk) l (layerAddr l t.val) (layerLeaf l t.val), Nat.mod_lt _ (htP_pos l)⟩

private def Search.pred {k : Option (Fin 4)} (s : Search k) (h : Hash) (i : Nat) : Bool :=
  accepts k s.target (h (s.query i))

private def Search.ctr {k : Option (Fin 4)} (s : Search k) (h : Hash) : Option Nat :=
  findCtrAux (s.pred h) (trialCount k) 0

private def Search.steps {k : Option (Fin 4)} (s : Search k) (h : Hash) : Nat :=
  findCtrSteps (s.pred h) (trialCount k) 0

private def Search.coord {k : Option (Fin 4)} (s : Search k) (i : Fin (trialCount k)) : BoundedQuery :=
  Budgets.bounded (s.query i.val) (s.bounded i.val)

private theorem Search.coord_injective {k : Option (Fin 4)} (s : Search k) :
    Function.Injective s.coord :=
  fun _ _ he => s.injective (congrArg asQuery he)

private theorem Search.answer_eq {k : Option (Fin 4)} (s : Search k) (f : FinHash)
    (i : Fin (trialCount k)) : extend ∅ f (s.query i.val) = f (s.coord i) := by
  simp [extend, s.bounded, Search.coord]

private theorem Search.pred_congr {k : Option (Fin 4)} (s : Search k) {h g : Hash}
    (he : ∀ q, grindDomain k q → h q = g q) : s.pred h = s.pred g := by
  funext i
  simp only [Search.pred, he _ (s.domain i)]

private theorem Search.pred_merge_nonGrind {k : Option (Fin 4)} (s : Search k) (f g : FinHash) :
    s.pred (extend ∅ (merge nonGrind f g)) = s.pred (extend ∅ g) := by
  apply s.pred_congr
  intro q hq
  simp [answer_merge, grindDomain_not_nonGrind hq]

private theorem ftsFor_merge (f g : FinHash) (sk : SecretKey) (msg : Message) :
    ftsFor (extend ∅ (merge nonGrind f g)) sk msg = ftsFor (extend ∅ f) sk msg := by
  unfold ftsFor
  rw [rand_congr (agrees_merge _ _) sk msg]

private theorem carry_target_congr {h g : Hash} (agree : Agrees h g) (sk : Node) (l : Fin 4)
    (ta : BitVec 64) (lf : Nat) : htTargetCF h sk l ta lf = htTargetCF g sk l ta lf := by
  apply congrArg (carryTarget l)
  unfold xmssAuthF
  dsimp only
  split
  · exact xmssNode_congr agree sk l ta _ _
  · rfl

private theorem wotsFor_merge (f g : FinHash) (sk : SecretKey) (l : Fin 4)
    (t : Fin (layerPositions l)) :
    wotsFor (extend ∅ (merge nonGrind f g)) sk l t = wotsFor (extend ∅ f) sk l t := by
  unfold wotsFor
  rw [childRoot_congr (agrees_merge _ _) (skSeedOf sk) l t.val]
  apply congrArg (wotsSearch l (layerLeaf l t.val) (layerAddr l t.val) _)
  apply Fin.ext
  exact carry_target_congr (agrees_merge _ _) (skSeedOf sk) l _ _

private theorem Search.uniform_trials {k : Option (Fin 4)} (s : Search k) :
    𝒮[(fun f => f ∘ s.coord) <$> drawTable] = 𝒮[$ᵗ (Fin (trialCount k) → BitVec 256)] := by
  classical
  rw [map_eq_bind_pure_comp]
  unfold drawTable
  exact @evalSPMF_uniformSample_map_comp_injective (Fin (trialCount k)) BoundedQuery (BitVec 256)
    _ _ _ _ _ _ tableSampler _ s.coord_injective

private theorem findCtr_none (p : Nat → Bool) (n start : Nat) :
    findCtrAux p n start = none ↔ ∀ i : Fin n, p (start + i.val) = false := by
  induction n generalizing start with
  | zero => simp [findCtrAux]
  | succ n ih =>
    rw [findCtrAux, Fin.forall_fin_succ]
    cases h : p start <;>
      simp [h, ih, Fin.val_succ, Nat.add_right_comm, Nat.add_assoc]

private theorem Search.ctr_none {k : Option (Fin 4)} (s : Search k) (f : FinHash) :
    s.ctr (extend ∅ f) = none ↔ ∀ i, accepts k s.target (f (s.coord i)) ≠ true := by
  rw [Search.ctr, findCtr_none]
  simp only [Nat.zero_add]
  simp only [Search.pred, s.answer_eq, Bool.not_eq_true]

/-- Lower bounds on acceptance probabilities in units of one billionth. -/
private def minAccept : Option (Fin 4) → Nat
  | none => 12526
  | some l => ![20375, 16766, 18074, 28546] l

private def failExponent : Option (Fin 4) → Nat
  | none => 606
  | some l => ![246, 202, 218, 172] l

private def acceptCount : Option (Fin 4) → Nat
  | none => HMSG_ACCEPT_COUNT
  | some l => layerCount l * 2 ^ 128

private theorem card_words (test : BitVec 64 → BitVec 64 → Bool) (count : Nat)
    (lower : (Finset.univ.filter (fun p : BitVec 64 × BitVec 64 => test p.1 p.2 = true)).card = count) :
    (Finset.univ.filter (fun x : BitVec 256 => test (x.extractLsb' 0 64) (x.extractLsb' 64 64) = true)).card = count * 2^128 := by
  let split : BitVec 256 ≃ (BitVec 64 × BitVec 64) × BitVec 128 :=
    { toFun := fun x => ((x.extractLsb' 0 64, x.extractLsb' 64 64), x.extractLsb' 128 128)
      invFun := fun ⟨⟨a, b⟩, c⟩ => c ++ (b ++ a)
      left_inv := fun x => by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [BitVec.getLsbD_append]
        by_cases h1 : i < 128
        · rw [if_pos h1, BitVec.getLsbD_append]
          by_cases h2 : i < 64
          · rw [if_pos h2, BitVec.getLsbD_extractLsb']; simp [h2]
          · rw [if_neg h2, BitVec.getLsbD_extractLsb']
            have h3 : i - 64 < 64 := by omega
            have h4 : 64 + (i - 64) = i := by omega
            simp [h3, h4]
        · rw [if_neg h1, BitVec.getLsbD_extractLsb']
          have h3 : i - 128 < 128 := by omega
          have h4 : 128 + (i - 128) = i := by omega
          simp [h3, h4]
      right_inv := fun ⟨⟨a, b⟩, c⟩ => by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
          rw [BitVec.getLsbD_append, if_pos (by omega : i < 128),
              BitVec.getLsbD_append, if_pos hi]
        · apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
          rw [BitVec.getLsbD_append, if_pos (by omega : 64 + i < 128),
              BitVec.getLsbD_append, if_neg (by omega : ¬ (64 + i < 64)),
              Nat.add_sub_cancel_left]
        · apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
          rw [BitVec.getLsbD_append, if_neg (by omega : ¬ (128 + i < 128)),
              Nat.add_sub_cancel_left] }
  have hbij :
      (Finset.univ.filter (fun x : BitVec 256 =>
        test (x.extractLsb' 0 64) (x.extractLsb' 64 64) = true)).card =
      (Finset.univ.filter (fun p : (BitVec 64 × BitVec 64) × BitVec 128 =>
        test p.1.1 p.1.2 = true)).card :=
    Finset.card_bij (fun x _ => split x)
      (fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, split] at hx ⊢; exact hx)
      (fun _ _ _ _ h => split.injective h)
      (fun y hy => ⟨split.symm y, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        have hs := split.apply_symm_apply y
        have h1 : (split.symm y).extractLsb' 0 64 = y.1.1 := congrArg (fun z => z.1.1) hs
        have h2 : (split.symm y).extractLsb' 64 64 = y.1.2 := congrArg (fun z => z.1.2) hs
        rw [h1, h2]; exact hy, split.apply_symm_apply y⟩)
  rw [hbij]
  have hprod :
      (Finset.univ.filter (fun p : (BitVec 64 × BitVec 64) × BitVec 128 =>
        test p.1.1 p.1.2 = true)) =
      (Finset.univ.filter (fun p : BitVec 64 × BitVec 64 => test p.1 p.2 = true)) ×ˢ
        (Finset.univ : Finset (BitVec 128)) := by
    ext ⟨p, q⟩; simp
  have hcard128 : (Finset.univ : Finset (BitVec 128)).card = 2 ^ 128 := by
    simp
  rw [hprod, Finset.card_product, lower, hcard128]


private theorem card_accepts (k : Option (Fin 4)) (t : Target k) :
    (Finset.univ.filter (fun a => accepts k t a = true)).card = acceptCount k := by
  cases k with
  | none => exact card_hmsgAccept
  | some l => exact card_words (fun lo hi => wotsAcceptC l lo hi t.val) (layerCount l) (card_wotsAcceptC_pairs l t.val t.isLt)

private noncomputable def badRate (k : Option (Fin 4)) : ℝ :=
  (↑(10 ^ 9 - minAccept k : Nat) : ℝ) / 10 ^ 9

private theorem badRate_nonneg (k : Option (Fin 4)) : 0 ≤ badRate k := by
  unfold badRate
  positivity

private theorem card_filter_not {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p]
    {total good : Nat} (htotal : Fintype.card α = total) (hgood : (Finset.univ.filter p).card = good) :
    (Finset.univ.filter (fun a => ¬p a)).card = total - good := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α)) p
  rw [Finset.card_univ, htotal, hgood] at h
  omega

private theorem badProbability_le (k : Option (Fin 4)) (t : Target k) :
    Pr[fun a => accepts k t a ≠ true | ($ᵗ BitVec 256)] ≤ ENNReal.ofReal (badRate k) := by
  have hc := card_filter_not (fun a => accepts k t a = true) (card_bits 256) (card_accepts k t)
  rw [probEvent_uniformSample, hc, card_bits, badRate, ENNReal.ofReal_div_of_pos (by positivity)]
  simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 10),
    ENNReal.ofReal_ofNat]
  have h : (2 ^ 256 - acceptCount k) * 10 ^ 9 ≤ (10 ^ 9 - minAccept k) * 2 ^ 256 := by
    cases k with
    | none => decide
    | some l => fin_cases l <;> decide
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    fraction_le (2 ^ 256 - acceptCount k) (2 ^ 256) (10 ^ 9 - minAccept k) (10 ^ 9)
      (by decide) (by decide) h

private theorem uniform_all_bad (k : Option (Fin 4)) (t : Target k) (n : Nat) :
    Pr[fun f : Fin n → BitVec 256 => ∀ i, accepts k t (f i) ≠ true | ($ᵗ (Fin n → BitVec 256))] =
      Pr[fun a => accepts k t a ≠ true | ($ᵗ BitVec 256)] ^ n := by
  classical
  let e : {f : Fin n → BitVec 256 // ∀ i, accepts k t (f i) ≠ true} ≃
      (Fin n → {a : BitVec 256 // accepts k t a ≠ true}) :=
    ⟨fun f i => ⟨f.val i, f.property i⟩, fun g => ⟨fun i => (g i).val, fun i => (g i).property⟩,
      by intro _; rfl, by intro _; rfl⟩
  simp only [probEvent_uniformSample, ← Fintype.card_subtype]
  rw [Fintype.card_congr e, Fintype.card_pi_const, Fintype.card_pi_const, cast_div_pow]

private theorem bad_tail_real (k : Option (Fin 4)) :
    badRate k ^ trialCount k ≤ 1 / (2 : ℝ) ^ failExponent k := by
  have hnum : (failExponent k : ℝ) * 0.6931471808 ≤
      (trialCount k : ℝ) * (1 - badRate k) := by
    cases k with
    | none => norm_num [failExponent, trialCount, BGS_GM, badRate, minAccept]
    | some l =>
      fin_cases l <;> norm_num [failExponent, trialCount, htGm, htCtrBits, badRate, minAccept]
  have hlog := (mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (Nat.cast_nonneg (failExponent k))).trans hnum
  calc
    _ ≤ Real.exp (badRate k - 1) ^ trialCount k := by
      apply pow_le_pow_left₀ (badRate_nonneg k) _ _
      linarith [Real.add_one_le_exp (badRate k - 1)]
    _ = Real.exp ((trialCount k : ℝ) * (badRate k - 1)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-(failExponent k : ℝ) * Real.log 2) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = _ := by
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]

private theorem search_tail {k : Option (Fin 4)} (s : Search k) :
    Pr[fun f => s.ctr (extend ∅ f) = none | drawTable] ≤ 1 / (2 : ENNReal) ^ failExponent k := by
  simp_rw [s.ctr_none]
  change Pr[(fun g : Fin (trialCount k) → BitVec 256 => ∀ i, accepts k s.target (g i) ≠ true) ∘
    (fun f => f ∘ s.coord) | drawTable] ≤ _
  rw [← probEvent_map, event_eq_of_law s.uniform_trials, uniform_all_bad]
  apply (pow_le_pow_left' (badProbability_le k s.target) _).trans
  simpa only [ENNReal.ofReal_pow (badRate_nonneg k), ENNReal.ofReal_div_of_pos (by positivity :
    (0 : ℝ) < 2 ^ failExponent k), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (bad_tail_real k)


private def signingFailure (h : Hash) (sk : SecretKey) : Prop :=
  (∃ msg, (ftsFor h sk msg).ctr h = none) ∨
    (∃ (l : Fin 4) (t : Fin (layerPositions l)), (wotsFor h sk l t).ctr h = none)

private theorem dyadic_union (positions trials bits : Nat) (hle : positions + bits ≤ trials) :
    (2 : ENNReal) ^ positions * (1 / (2 : ENNReal) ^ trials) ≤ 1 / (2 : ENNReal) ^ bits := by
  rw [← mul_div_assoc, mul_one, ENNReal.div_le_iff (by positivity) (by finiteness),
    ← ENNReal.mul_div_right_comm,
    ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness)), one_mul, ← pow_add]
  exact pow_right_mono₀ (by norm_num) hle

private theorem finite_union {A : Type} [Fintype A] (event : A → FinHash → Prop)
    (bound : FinHash → Prop) (hbound : ∀ f, bound f ↔ ∃ a, event a f) (ε : ENNReal)
    (h : ∀ a, Pr[event a | drawTable] ≤ ε) :
    Pr[bound | drawTable] ≤ (Fintype.card A : ENNReal) * ε := by
  classical
  have he : bound = (fun f => ∃ a, a ∈ (Finset.univ : Finset A) ∧ event a f) := by
    funext f
    apply propext
    simpa only [Finset.mem_univ, true_and] using hbound f
  rw [he]
  refine (probEvent_exists_finset_le_sum Finset.univ drawTable event).trans ?_
  calc
    _ ≤ ∑ _a : A, ε := Finset.sum_le_sum (fun a _ => h a)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

private theorem fixed_search_union {A : Type} [Fintype A] {k : Option (Fin 4)}
    (s : A → Search k) (positionBits boundBits : Nat) (hc : Fintype.card A ≤ 2 ^ positionBits)
    (ht : positionBits + boundBits ≤ failExponent k) :
    Pr[fun f => ∃ a, (s a).ctr (extend ∅ f) = none | drawTable] ≤ 1 / (2 : ENNReal) ^ boundBits := by
  refine (finite_union (fun a f => (s a).ctr (extend ∅ f) = none) _ (fun _ => Iff.rfl) _
    (fun a => search_tail (s a))).trans ?_
  have hc' : (Fintype.card A : ENNReal) ≤ 2 ^ positionBits := by exact_mod_cast hc
  exact (mul_le_mul' hc' le_rfl).trans (dyadic_union _ _ _ ht)

private theorem conditional_failure (sk : SecretKey) (f : FinHash) :
    Pr[fun g => signingFailure (extend ∅ (merge nonGrind f g)) sk | drawTable] ≤
      1 / (2 : ENNReal) ^ (160 : Nat) := by
  let fts : FinHash → Prop := fun g => ∃ msg, (ftsFor (extend ∅ f) sk msg).ctr (extend ∅ g) = none
  let wots : Fin 4 → FinHash → Prop := fun l g =>
    ∃ t, (wotsFor (extend ∅ f) sk l t).ctr (extend ∅ g) = none
  have he : (fun g => signingFailure (extend ∅ (merge nonGrind f g)) sk) =
      fun g => fts g ∨ ∃ l, wots l g := by
    funext g
    simp only [signingFailure, fts, wots, ftsFor_merge, wotsFor_merge, Search.ctr,
      Search.pred_merge_nonGrind]
  rw [he]
  have hfts : Pr[fts | drawTable] ≤ 1 / (2 : ENNReal) ^ (161 : Nat) :=
    fixed_search_union (ftsFor (extend ∅ f) sk) 256 161 (card_bits 256).le (by decide)
  let positionBits (l : Fin 4) : Nat := ![37, 28, 18, 9] l
  have hwots (l : Fin 4) : Pr[wots l | drawTable] ≤ 1 / (2 : ENNReal) ^ (163 : Nat) :=
    fixed_search_union (wotsFor (extend ∅ f) sk l) (positionBits l) 163
      (by rw [Fintype.card_fin]; fin_cases l <;> decide) (by fin_cases l <;> decide)
  have hu := finite_union wots _ (fun _ => Iff.rfl) _ hwots
  rw [Fintype.card_fin, show (↑(4 : Nat) : ENNReal) = 2 ^ (2 : Nat) by norm_num] at hu
  have hall := hu.trans (dyadic_union 2 163 161 (by decide))
  refine (probEvent_or_le drawTable fts _).trans ((add_le_add hfts hall).trans ?_)
  rw [← two_mul]
  simpa only [pow_one] using dyadic_union 1 161 160 (by decide)

private theorem any_signing_failure (sk : SecretKey) :
    Pr[fun f => signingFailure (extend ∅ f) sk | drawTable] ≤ FAILURE := by
  refine (event_merge nonGrind _ _ (conditional_failure sk)).trans ?_
  simpa only [pow_zero, one_mul, FAILURE] using dyadic_union 0 160 128 (by decide)

private theorem findWotsCtr_eq (h : Hash) (sk : SecretKey) (t : Fin HT_TOTAL_TREES) (l : Fin 4) :
    findWotsCtrCF h l (htLeafIdx t.val l) (htTreeAddr t.val l)
        (childRoot h (skSeedOf sk) l (layerIndex l t).val) (htTargetCF h (skSeedOf sk) l (htTreeAddr t.val l) (htLeafIdx t.val l)) =
      (wotsFor h sk l (layerIndex l t)).ctr h := by
  rw [layer_leaf_eq, layer_addr_eq]
  rfl

private theorem sign_layer_succeeds (h : Hash) (sk : SecretKey) (t : Fin HT_TOTAL_TREES) (l : Fin 4)
    (ok : (wotsFor h sk l (layerIndex l t)).ctr h ≠ none) :
    ∃ sig, v3SignHtLayerCF h (skSeedOf sk) t.val l
        (childRoot h (skSeedOf sk) l (layerIndex l t).val) =
      some (sig, xmssRootF h (skSeedOf sk) l (htTreeAddr t.val l)) := by
  unfold v3SignHtLayerCF
  dsimp only [Bind.bind, Option.bind, Pure.pure]
  cases hc : findWotsCtrCF h l (htLeafIdx t.val l) (htTreeAddr t.val l)
      (childRoot h (skSeedOf sk) l (layerIndex l t).val) (htTargetCF h (skSeedOf sk) l (htTreeAddr t.val l) (htLeafIdx t.val l)) with
  | none => exact (ok ((findWotsCtr_eq h sk t l).symm.trans hc)).elim
  | some ctr =>
    dsimp only [htTargetCF,authZero] at hc
    rw [hc]
    exact ⟨_, rfl⟩

private theorem sign_succeeds (h : Hash) (sk : SecretKey) (msg : Message)
    (ok : ¬signingFailure h sk) : ∃ s, v3SignStructCF h sk msg = some s := by
  let r := loNode (h (reqPrfMsg (skPrfOf sk) msg))
  have hfts : findFtsCtrF h r msg ≠ none := fun hn => ok (Or.inl ⟨msg, hn⟩)
  cases hc : findFtsCtrF h r msg with
  | none => exact (hfts hc).elim
  | some ctr =>
    let t := (decodeHMsg (h (reqHMsg ctr r msg))).treeIdx
    have good (l : Fin 4) : (wotsFor h sk l (layerIndex l t)).ctr h ≠ none :=
      fun hn => ok (Or.inr ⟨l, layerIndex l t, hn⟩)
    obtain ⟨s0, h0⟩ := sign_layer_succeeds h sk t ⟨0, by decide⟩ (good _)
    obtain ⟨s1, h1⟩ := sign_layer_succeeds h sk t ⟨1, by decide⟩ (good _)
    obtain ⟨s2, h2⟩ := sign_layer_succeeds h sk t ⟨2, by decide⟩ (good _)
    obtain ⟨s3, h3⟩ := sign_layer_succeeds h sk t ⟨3, by decide⟩ (good _)
    have h0' : v3SignHtLayerCF h (skSeedOf sk) t.val ⟨0, by decide⟩ (bgsRootF h (skSeedOf sk) (BitVec.ofNat 64 t.val)) =
        some (s0, xmssRootF h (skSeedOf sk) ⟨0, by decide⟩ (htTreeAddr t.val ⟨0, by decide⟩)) := by
      simpa only [childRoot, layerIndex, layerShift, pow_zero, Nat.div_one] using h0
    have h1' : v3SignHtLayerCF h (skSeedOf sk) t.val ⟨1, by decide⟩ (xmssRootF h (skSeedOf sk) ⟨0, by decide⟩ (htTreeAddr t.val ⟨0, by decide⟩)) =
        some (s1, xmssRootF h (skSeedOf sk) ⟨1, by decide⟩ (htTreeAddr t.val ⟨1, by decide⟩)) := h1
    have h2' : v3SignHtLayerCF h (skSeedOf sk) t.val ⟨2, by decide⟩ (xmssRootF h (skSeedOf sk) ⟨1, by decide⟩ (htTreeAddr t.val ⟨1, by decide⟩)) =
        some (s2, xmssRootF h (skSeedOf sk) ⟨2, by decide⟩ (htTreeAddr t.val ⟨2, by decide⟩)) := h2
    have h3' : v3SignHtLayerCF h (skSeedOf sk) t.val ⟨3, by decide⟩ (xmssRootF h (skSeedOf sk) ⟨2, by decide⟩ (htTreeAddr t.val ⟨2, by decide⟩)) =
        some (s3, xmssRootF h (skSeedOf sk) ⟨3, by decide⟩ (htTreeAddr t.val ⟨3, by decide⟩)) := h3
    unfold v3SignStructCF
    dsimp only [Bind.bind, Option.bind, Pure.pure]
    rw [show findFtsCtrF h (loNode (h (reqPrfMsg (skPrfOf sk) msg))) msg = some ctr from hc]
    simp only
    dsimp only [t, r] at h0' h1' h2' h3'
    simp only [h0', h1', h2', h3']
    exact ⟨_, rfl⟩

theorem v3_completeness (href : V3OutputRefines) (hbnd : V3QueriesBounded) :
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
  refine (probEvent_mono (q := fun f => signingFailure (extend ∅ f) sk) ?_).trans (any_signing_failure sk)
  intro f _ hfail
  by_contra hn
  apply hfail
  apply all_messages_success sk
  intro msg
  obtain ⟨s, hs⟩ := sign_succeeds (extend ∅ f) sk msg hn
  exact honest_success href _ sk msg s hs


private theorem expectation_map {A B : Type} (p : ProbComp A) (f : A → B) (v : B → ENNReal) :
    expectedValue (f <$> p) v = expectedValue p (v ∘ f) := by
  rw [map_eq_bind_pure_comp, expectation_bind]
  simp only [Function.comp_def, expectation_pure]

private theorem expectation_if {A : Type} (p : ProbComp A) (event : A → Prop)
    [DecidablePred event] (a b : ENNReal) :
    expectedValue p (fun x => if event x then a else b) =
      Pr[event | p] * a + Pr[fun x => ¬event x | p] * b := by
  have he (x : A) : (if event x then a else b) =
      (if event x then 1 else 0) * a + (if ¬event x then 1 else 0) * b := by
    by_cases h : event x <;> simp [h]
  simp only [he, expectedValue_add, expectedValue_mul_const, expectedValue_ite_one]

private def scan (accept : BitVec 256 → Bool) : {n : Nat} → (Fin n → BitVec 256) → Nat
  | 0, _ => 0
  | _ + 1, g => if accept (g 0) then 1 else 1 + scan accept (fun i => g i.succ)

private theorem scan_eq_steps (accept : BitVec 256 → Bool) (pred : Nat → Bool)
    (n start : Nat) (g : Fin n → BitVec 256)
    (agree : ∀ i : Fin n, accept (g i) = pred (start + i.val)) :
    scan accept g = findCtrSteps pred n start := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [scan, findCtrSteps, show pred start = accept (g 0) from (agree 0).symm]
    split
    · rfl
    · congr 1
      apply ih
      intro i
      rw [agree i.succ]
      congr 1
      simp only [Fin.val_succ]
      omega

private def headTail (n : Nat) :
    BitVec 256 × (Fin n → BitVec 256) ≃ (Fin (n + 1) → BitVec 256) where
  toFun x := Fin.cons x.1 x.2
  invFun g := (g 0, fun i => g i.succ)
  left_inv x := by simp
  right_inv g := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp

private noncomputable def stepBase : ENNReal :=
  ENNReal.ofReal (100000296145 / 100000000000)

private def momentExtra : Option (Fin 4) → Nat
  | none => 310
  | some l => ![171, 215, 196, 116] l

private noncomputable def extraCap (k : Option (Fin 4)) : ENNReal :=
  ENNReal.ofReal ((momentExtra k : ℝ) / 1000)

private noncomputable def momentCap (k : Option (Fin 4)) : ENNReal := 1 + extraCap k

private theorem fixed_point_bound (k : Option (Fin 4)) :
    stepBase * (1 + ENNReal.ofReal (badRate k) * extraCap k) ≤ momentCap k := by
  unfold stepBase momentCap extraCap
  rw [← ENNReal.ofReal_one,
    ← ENNReal.ofReal_mul (badRate_nonneg k),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (mul_nonneg (badRate_nonneg k) (by positivity)),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 100000296145 / 100000000000),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  cases k with
  | none => norm_num [badRate, minAccept, momentExtra]
  | some l => fin_cases l <;> norm_num [badRate, minAccept, momentExtra]

/-- The truncated geometric moment follows by induction from a bound on the
one-step recurrence (R[p + (1-p)K]). -/
private theorem scan_moment (k : Option (Fin 4)) (t : Target k) (n : Nat) :
    expectedValue ($ᵗ (Fin n → BitVec 256)) (fun g => stepBase ^ scan (accepts k t) g) ≤ momentCap k := by
  induction n with
  | zero =>
    apply expectedValue_le_of_le
    intro g
    simp [scan, momentCap]
  | succ n ih =>
    rw [expectation_eq_of_law (uniform_pair_equiv (headTail n)).symm, expectation_bind]
    let p : ProbComp (BitVec 256) := $ᵗ BitVec 256
    let good (a : BitVec 256) : Prop := accepts k t a = true
    let bad : ENNReal := Pr[fun a => ¬good a | p]
    have hmass : Pr[good | p] + bad = 1 := by
      simpa only [p, probFailure_uniformSample, tsub_zero] using probEvent_compl p good
    have hbad : bad ≤ ENNReal.ofReal (badRate k) := badProbability_le k t
    calc
      _ ≤ expectedValue p (fun a => if good a then stepBase else stepBase * momentCap k) := by
        apply expectedValue_mono
        intro a
        rw [expectation_bind]
        simp only [expectation_pure, headTail, Equiv.coe_fn_mk, scan, Fin.cons_zero, Fin.cons_succ]
        by_cases ha : good a
        · rw [if_pos ha]
          apply expectedValue_le_of_le
          intro g
          simp [show accepts k t a = true from ha]
        · rw [if_neg ha]
          have he : ∀ g : Fin n → BitVec 256,
              stepBase ^ (if accepts k t a = true then 1 else 1 + scan (accepts k t) g) =
                stepBase ^ scan (accepts k t) g * stepBase := by
            intro g
            rw [if_neg (show ¬accepts k t a = true from ha), pow_add, pow_one, mul_comm stepBase]
          simp_rw [he]
          rw [expectedValue_mul_const, mul_comm stepBase]
          exact mul_le_mul_left ih _
      _ = Pr[good | p] * stepBase + bad * (stepBase * momentCap k) := expectation_if p good _ _
      _ = stepBase * (1 + bad * extraCap k) := by
        rw [momentCap]
        calc
          _ = stepBase * ((Pr[good | p] + bad) + bad * extraCap k) := by ring
          _ = _ := by rw [hmass]
      _ ≤ _ := (mul_le_mul_right (add_le_add le_rfl (mul_le_mul_left hbad _)) _).trans (fixed_point_bound k)

private theorem search_moment {k : Option (Fin 4)} (s : Search k) :
    expectedValue drawTable (fun f => stepBase ^ s.steps (extend ∅ f)) ≤ momentCap k := by
  have he (f : FinHash) : scan (accepts k s.target) (f ∘ s.coord) = s.steps (extend ∅ f) := by
    apply scan_eq_steps
    intro i
    rw [Nat.zero_add, Search.pred, s.answer_eq]
    rfl
  simp_rw [← he]
  change expectedValue drawTable ((fun g => stepBase ^ scan (accepts k s.target) g) ∘
    (fun f => f ∘ s.coord)) ≤ _
  rw [← expectation_map, expectation_eq_of_law s.uniform_trials]
  exact scan_moment k s.target _

private noncomputable def signExponent (count : Nat) : ℝ :=
  (COMPRESSION_TAIL_PARAMETER : ℝ) * count / BUDGET_SIGN

private noncomputable def detMoment : ENNReal := (2 : ENNReal) ^ signExponent SIGN_DET_COMPS_C

private theorem step_rpow_le : (2 : ENNReal) ^ signExponent 1 ≤ stepBase := by
  have he : (2 : ℝ) ^ ((16 : ℝ) / 3744996) ≤ 100000296145 / 100000000000 := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    calc
      _ ≤ Real.exp (0.6931471808 * (16 / 3744996)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (by norm_num))
      _ ≤ 1 / (1 - 0.6931471808 * (16 / 3744996)) :=
        Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      _ ≤ _ := by norm_num
  simpa only [stepBase, signExponent, COMPRESSION_TAIL_PARAMETER, BUDGET_SIGN, Nat.cast_ofNat,
    Nat.cast_one, mul_one, ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal he

private theorem signExponent_add (a b : Nat) :
    signExponent (a + b) = signExponent a + signExponent b := by
  unfold signExponent
  rw [Nat.cast_add, mul_add, add_div]

private theorem sign_moment_pointwise (det steps count : Nat) (h : count ≤ det + steps) :
    (2 : ENNReal) ^ signExponent count ≤ (2 : ENNReal) ^ signExponent det * stepBase ^ steps := by
  have hmono : signExponent count ≤ signExponent (det + steps) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (Nat.cast_nonneg _)
  have he : signExponent steps = signExponent 1 * (steps : ℝ) := by
    unfold signExponent
    push_cast
    ring
  calc
    _ ≤ (2 : ENNReal) ^ signExponent (det + steps) :=
      ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hmono
    _ = (2 : ENNReal) ^ signExponent det * ((2 : ENNReal) ^ signExponent 1) ^ steps := by
      rw [signExponent_add, ENNReal.rpow_add _ _ (by norm_num) (by finiteness), he,
        ENNReal.rpow_mul, ENNReal.rpow_natCast]
    _ ≤ _ := mul_le_mul_right (pow_le_pow_left' step_rpow_le _) _

private theorem detMoment_bound : detMoment ≤ ENNReal.ofReal ((2 : ℝ) ^ (14 : Nat) * (152 / 100)) := by
  have hsmall : Real.exp (416 / 1000) ≤ 152 / 100 := by
    refine (Real.exp_bound' (x := 416/1000) (by norm_num) (by norm_num) (n := 5) (by decide)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hfrac : Real.log 2 * ((16 : ℝ) * 3417318 / 3744996 - 14) ≤ 416 / 1000 := by
    refine (mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (by norm_num)).trans ?_
    norm_num
  have he : (2 : ℝ) ^ ((16 : ℝ) * 3417318 / 3744996) ≤ (2 : ℝ) ^ (14 : Nat) * (152 / 100) := by
    have hs : (16 : ℝ) * 3417318 / 3744996 = (14 : ℝ) + ((16 : ℝ) * 3417318 / 3744996 - 14) := by ring
    rw [hs, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (2 : ℝ) ^ (14 : ℝ) = (2 : ℝ) ^ (14 : Nat) from Real.rpow_natCast _ _,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hfrac).trans hsmall) (by positivity)
  simpa only [detMoment, signExponent, COMPRESSION_TAIL_PARAMETER, SIGN_DET_COMPS_C, BUDGET_SIGN,
    Nat.cast_ofNat, ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    using ENNReal.ofReal_le_ofReal he


private def ftsTree (s : Search none) (h : Hash) : Fin HT_TOTAL_TREES :=
  match s.ctr h with
  | none => ⟨0, by decide⟩
  | some ctr => (decodeHMsg (h (s.query ctr))).treeIdx

private theorem ftsTree_congr (s : Search none) {h g : Hash}
    (he : ∀ q, hmsgDomain q → h q = g q) : ftsTree s h = ftsTree s g := by
  have hc : s.ctr h = s.ctr g := congrArg (fun p => findCtrAux p (trialCount none) 0) (s.pred_congr he)
  unfold ftsTree
  rw [hc]
  split
  · rfl
  · rw [he _ (s.domain _)]

private theorem wotsSteps_eq (h : Hash) (sk : SecretKey) (t : Fin HT_TOTAL_TREES) (l : Fin 4) :
    (wotsFor h sk l (layerIndex l t)).steps h =
      findCtrSteps (wotsGrindC h (skSeedOf sk) t.val l (childRoot h (skSeedOf sk) l (layerIndex l t).val))
        (htGm l + 1) 0 := by
  unfold wotsGrindC
  rw [layer_leaf_eq, layer_addr_eq]
  rfl

attribute [local irreducible] findCtrSteps

private theorem signCompBound_le_searches (h : Hash) (sk : SecretKey) (msg : Message) :
    let s := ftsFor h sk msg
    signCompBoundCF h sk msg ≤ SIGN_DET_COMPS_C +
      (s.steps h + ∑ l : Fin 4, (wotsFor h sk l (layerIndex l (ftsTree s h))).steps h) := by
  let s := ftsFor h sk msg
  change signCompBoundCF h sk msg ≤ SIGN_DET_COMPS_C +
    (s.steps h + ∑ l : Fin 4, (wotsFor h sk l (layerIndex l (ftsTree s h))).steps h)
  unfold signCompBoundCF
  dsimp only
  rw [show findFtsCtrF h (loNode (h (reqPrfMsg (skPrfOf sk) msg))) msg = s.ctr h from rfl]
  cases hc : s.ctr h with
  | none =>
    change 1 + s.steps h ≤ _
    exact (Nat.add_le_add_right (by decide : 1 ≤ SIGN_DET_COMPS_C) _).trans
      (Nat.add_le_add_left (Nat.le_add_right _ _) _)
  | some ctr =>
    let t := (decodeHMsg (h (reqHMsg ctr (loNode (h (reqPrfMsg (skPrfOf sk) msg))) msg))).treeIdx
    have ht : ftsTree s h = t := by rw [ftsTree, hc]; rfl
    rw [ht, Fin.sum_univ_four]
    let steps (l : Fin 4) := (wotsFor h sk l (layerIndex l t)).steps h
    change _ ≤ SIGN_DET_COMPS_C + (s.steps h +
      (steps ⟨0, by decide⟩ + steps ⟨1, by decide⟩ + steps ⟨2, by decide⟩ + steps ⟨3, by decide⟩))
    dsimp only [steps]
    rw [wotsSteps_eq, wotsSteps_eq, wotsSteps_eq, wotsSteps_eq]
    have h0 : childRoot h (skSeedOf sk) ⟨0, by decide⟩ (layerIndex ⟨0, by decide⟩ t).val =
        bgsRootF h (skSeedOf sk) (BitVec.ofNat 64 t.val) := by
      change bgsRootF h (skSeedOf sk) (BitVec.ofNat 64 (t.val / 1)) = _
      rw [Nat.div_one]
    have h1 : childRoot h (skSeedOf sk) ⟨1, by decide⟩ (layerIndex ⟨1, by decide⟩ t).val =
        xmssRootF h (skSeedOf sk) ⟨0, by decide⟩ (htTreeAddr t.val ⟨0, by decide⟩) := rfl
    have h2 : childRoot h (skSeedOf sk) ⟨2, by decide⟩ (layerIndex ⟨2, by decide⟩ t).val =
        xmssRootF h (skSeedOf sk) ⟨1, by decide⟩ (htTreeAddr t.val ⟨1, by decide⟩) := rfl
    have h3 : childRoot h (skSeedOf sk) ⟨3, by decide⟩ (layerIndex ⟨3, by decide⟩ t).val =
        xmssRootF h (skSeedOf sk) ⟨2, by decide⟩ (htTreeAddr t.val ⟨2, by decide⟩) := rfl
    have hs : s.steps h =
        findCtrSteps (fun ctr => hmsgAccept (h (reqHMsg ctr (loNode (h (reqPrfMsg (skPrfOf sk) msg))) msg)))
          (BGS_GM + 1) 0 := rfl
    rw [h0, h1, h2, h3, hs]
    simp only [t, Nat.add_assoc]
    exact le_rfl

private theorem answer_fts_view (f a b : FinHash) {q : Query} (hq : hmsgDomain q) :
    extend ∅ (merge nonGrind f (merge hmsgDomain a b)) q = extend ∅ a q := by
  simp [answer_merge, hq, grindDomain_not_nonGrind (k := none) hq]

private theorem answer_wots_view (f a b : FinHash) (l : Fin 4) {q : Query} (hq : wotsDomain l q) :
    extend ∅ (merge nonGrind f (merge hmsgDomain a b)) q = extend ∅ b q := by
  simp [answer_merge, wots_not_hmsg hq, grindDomain_not_nonGrind (k := some l) hq]

private theorem sign_under_tables (f a b : FinHash) (sk : SecretKey) (msg : Message) :
    let s := ftsFor (extend ∅ f) sk msg
    let t := ftsTree s (extend ∅ a)
    signCompBoundCF (extend ∅ (merge nonGrind f (merge hmsgDomain a b))) sk msg ≤
      SIGN_DET_COMPS_C + (s.steps (extend ∅ a) +
        ∑ l : Fin 4, (wotsFor (extend ∅ f) sk l (layerIndex l t)).steps (extend ∅ b)) := by
  dsimp only
  let full := extend ∅ (merge nonGrind f (merge hmsgDomain a b))
  have he (q : Query) : hmsgDomain q → full q = extend ∅ a q := answer_fts_view f a b
  have hf (s : Search none) : s.steps full = s.steps (extend ∅ a) :=
    congrArg (fun p => findCtrSteps p (trialCount none) 0) (s.pred_congr he)
  have hw (l : Fin 4) (s : Search (some l)) : s.steps full = s.steps (extend ∅ b) :=
    congrArg (fun p => findCtrSteps p (trialCount (some l)) 0)
      (s.pred_congr (fun _ => answer_wots_view f a b l))
  have h := signCompBound_le_searches full sk msg
  dsimp only at h
  change signCompBoundCF full sk msg ≤ _
  have hs : ftsFor full sk msg = ftsFor (extend ∅ f) sk msg := ftsFor_merge f _ sk msg
  have ht (l : Fin 4) (t : Fin (layerPositions l)) :
      wotsFor full sk l t = wotsFor (extend ∅ f) sk l t := wotsFor_merge f _ sk l t
  rw [hs, ftsTree_congr _ he] at h
  simp only [ht, hf, hw] at h
  exact h

private theorem wots_product_moment (h : Hash) (sk : SecretKey) (t : Fin HT_TOTAL_TREES) :
    expectedValue drawTable (fun b =>
      ∏ l : Fin 4, stepBase ^ (wotsFor h sk l (layerIndex l t)).steps (extend ∅ b)) ≤
      ∏ l : Fin 4, momentCap (some l) := by
  classical
  let v (l : Fin 4) (f : FinHash) := stepBase ^ (wotsFor h sk l (layerIndex l t)).steps (extend ∅ f)
  have own (l : Fin 4) (f g : FinHash) : v l (merge (wotsDomain l) f g) = v l f := by
    unfold v Search.steps
    rw [Search.pred_congr _ (g := extend ∅ f) (by
      intro q hq
      change wotsDomain l q at hq
      simp [answer_merge, hq])]
  have other {l m : Fin 4} (ne : m ≠ l) (f g : FinHash) :
      v m (merge (wotsDomain l) f g) = v m g := by
    unfold v Search.steps
    rw [Search.pred_congr _ (g := extend ∅ g) (by
      intro q hq
      simp [answer_merge, wots_disjoint ne hq])]
  suffices ∀ I : Finset (Fin 4), expectedValue drawTable (fun f => ∏ l ∈ I, v l f) ≤
      ∏ l ∈ I, momentCap (some l) from this Finset.univ
  intro I
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using expectedValue_le_of_le drawTable (fun _ => le_rfl)
  | @insert l I hl ih =>
    rw [expectation_merge (wotsDomain l)]
    have he (f g : FinHash) : (∏ m ∈ I, v m (merge (wotsDomain l) f g)) = ∏ m ∈ I, v m g :=
      Finset.prod_congr rfl fun m hm => by
        have hn : m ≠ l := fun hml => hl (hml ▸ hm)
        exact other hn f g
    simp only [Finset.prod_insert hl, own, he]
    calc
      _ = expectedValue drawTable (v l) *
          expectedValue drawTable (fun g => ∏ m ∈ I, v m g) := by
        simp_rw [mul_comm (v l _), expectedValue_mul_const]
        simp_rw [mul_comm (expectedValue drawTable (fun g => ∏ m ∈ I, v m g)), expectedValue_mul_const]
      _ ≤ _ := mul_le_mul' (search_moment (wotsFor h sk l (layerIndex l t))) ih

private theorem totalMoment_bound :
    (momentCap none * (∏ l : Fin 4, momentCap (some l))) * detMoment ≤
      (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER := by
  refine (mul_le_mul_right detMoment_bound _).trans ?_
  have hreal :
      ((1 + 310 / 1000 : ℝ) * ((1 + 171 / 1000) * (1 + 215 / 1000) *
        (1 + 196 / 1000) * (1 + 116 / 1000))) * (2 ^ (14 : Nat) * (152 / 100)) ≤ 2 ^ (16 : Nat) := by
    norm_num
  have hr := ENNReal.ofReal_le_ofReal hreal
  simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_add, ENNReal.ofReal_one,
    ENNReal.ofReal_pow, ENNReal.ofReal_ofNat] at hr
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ (14 : Nat)),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  rw [Fin.prod_univ_four]
  exact hr

private theorem signing_moment (sk : SecretKey) (msg : Message) :
    expectedValue drawTable (fun f => (2 : ENNReal) ^ signExponent (signCompBoundCF (extend ∅ f) sk msg)) ≤
      (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER := by
  rw [expectation_merge nonGrind]
  refine (expectedValue_le_of_le drawTable (c := (momentCap none *
    (∏ l : Fin 4, momentCap (some l))) * detMoment) ?_).trans totalMoment_bound
  intro f
  rw [expectation_merge hmsgDomain]
  let s := ftsFor (extend ∅ f) sk msg
  let u (a : FinHash) : ENNReal := stepBase ^ s.steps (extend ∅ a)
  let v (a b : FinHash) : ENNReal :=
    ∏ l : Fin 4, stepBase ^ (wotsFor (extend ∅ f) sk l
      (layerIndex l (ftsTree s (extend ∅ a)))).steps (extend ∅ b)
  calc
    _ ≤ expectedValue drawTable (fun a =>
        expectedValue drawTable (fun b => v a b * (u a * detMoment))) := by
      apply expectedValue_mono
      intro a
      apply expectedValue_mono
      intro b
      have h := sign_under_tables f a b sk msg
      refine (sign_moment_pointwise _ _ _ h).trans_eq ?_
      change detMoment * stepBase ^ (_ + _) = v a b * (u a * detMoment)
      rw [pow_add]
      change detMoment * (u a * stepBase ^ _) = v a b * (u a * detMoment)
      rw [show v a b = stepBase ^ ∑ l : Fin 4,
          (wotsFor (extend ∅ f) sk l (layerIndex l (ftsTree s (extend ∅ a)))).steps (extend ∅ b) from
        Finset.prod_pow_eq_pow_sum _ _ _]
      simp only [mul_assoc, mul_comm]
      rfl
    _ ≤ _ := by
      simp_rw [expectedValue_mul_const]
      calc
        _ ≤ expectedValue drawTable (fun a =>
            (∏ l : Fin 4, momentCap (some l)) * (u a * detMoment)) := by
          apply expectedValue_mono
          intro a
          exact mul_le_mul_left (wots_product_moment _ _ _) _
        _ = (expectedValue drawTable u * (∏ l : Fin 4, momentCap (some l))) * detMoment := by
          simp_rw [← mul_assoc, mul_comm (∏ l : Fin 4, momentCap (some l)), expectedValue_mul_const]
        _ ≤ _ := mul_le_mul_left (mul_le_mul_left (search_moment s) _) _

private theorem honest_keygen_compressions (href : V3OutputRefines) (hcomp : V3CompressionBounds)
    (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (Images.submission.honest sk msg)).compressions .keygen ≤ BUDGET_KEYGEN := by
  simp only [Submission.honest, evalWithAnswerFn_bind, href.1 h sk]
  split <;> simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    Function.update_apply, reduceCtorEq, ↓reduceIte]
  all_goals exact (hcomp.1 h sk).trans (by decide)

private theorem honest_sign_compressions (href : V3OutputRefines) (hcomp : V3CompressionBounds)
    (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (Images.submission.honest sk msg)).compressions .sign ≤ signCompBoundCF h sk msg := by
  simp only [Submission.honest, evalWithAnswerFn_bind, href.1 h sk]
  split <;> simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    Function.update_apply, reduceCtorEq, ↓reduceIte]
  all_goals exact hcomp.2 h sk msg

attribute [local irreducible] signCompBoundCF

private theorem honest_expectation (hbnd : V3QueriesBounded) (sk : SecretKey) (msg : Message)
    (value : HonestResult → ENNReal) :
    expectedValue (withRandomOracle (Images.submission.honest sk msg)) value =
      expectedValue drawTable (fun f => value (evalWithAnswerFn (extend ∅ f) (Images.submission.honest sk msg))) := by
  rw [withRandomOracle, expectation_eq_of_law (eager _ (honest_bounded hbnd sk msg) ∅),
    expectation_bind]
  simp only [expectation_pure]

private theorem signExponent_mono {a b : Nat} (h : a ≤ b) : signExponent a ≤ signExponent b :=
  div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem v3_compressionBudgets (href : V3OutputRefines) (hcomp : V3CompressionBounds)
    (hbnd : V3QueriesBounded) : Images.submission.CompressionBudgets := by
  intro sk program budget hb
  rw [expectation_bind]
  apply expectedValue_le_of_le
  intro msg
  rw [honest_expectation hbnd]
  cases program <;> simp only [Program.budget, Option.some.injEq, reduceCtorEq] at hb
  · subst budget
    apply expectedValue_le_of_le
    intro f
    exact moment_of_bound _ _ (by decide) (honest_keygen_compressions href hcomp (extend ∅ f) sk msg)
  · subst budget
    refine (expectedValue_mono drawTable ?_).trans (signing_moment sk msg)
    intro f
    exact ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
      (signExponent_mono (honest_sign_compressions href hcomp (extend ∅ f) sk msg))

end ShrincsGolfCandidate.V3.Budgets
