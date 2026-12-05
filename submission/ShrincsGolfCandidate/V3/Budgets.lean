import ShrincsGolfCandidate.V3.Selective2940HonestWire
import ShrincsGolf
import ShrincsGolfCandidate.V3.Images
import ShrincsGolfCandidate.V3.BgsCode
import ShrincsGolfCandidate.V3.Digits
import ShrincsGolfCandidate.V3.Requests
import ShrincsGolfCandidate.V3.ShortWireBase
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ShrincsGolfCandidate.V3.NumericBounds

namespace ShrincsGolfCandidate.V3.Budgets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open BgsCode Digits Requests Spec
open scoped ENNReal BigOperators

set_option backward.isDefEq.respectTransparency false

def V3OutputRefines : Prop :=
  (∀ h sk, (evalWithAnswerFn h (Images.submission.run .keygen sk)).output = some (Spec.v3KeygenF h sk)) ∧
  (∀ h sk msg, (evalWithAnswerFn h (Images.submission.run .sign (sk, msg))).output = (Spec.v3SignStructF h sk msg).map (fun p => Selective2940.compact (Spec.encodeSig p))) ∧
  (∀ h msg pk sig, (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).output =
    if Spec.v3VerifyShortF h msg pk (Selective2940.widen sig) then some () else none)

def V3CompressionBounds : Prop :=
  (∀ h sk, (evalWithAnswerFn h (Images.submission.run .keygen sk)).compressions ≤ Spec.KEYGEN_COMPS) ∧
  (∀ h sk msg, (evalWithAnswerFn h (Images.submission.run .sign (sk, msg))).compressions ≤ Spec.signCompBoundF h sk msg)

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
    (sk : SecretKey) (msg : Message) (s : Sig) (hs : v3SignStructF h sk msg = some s) (hr : InRange s) :
    (evalWithAnswerFn h (Images.submission.honest sk msg)).success = true := by
  simp only [Submission.honest, evalWithAnswerFn_bind, href.1 h sk, href.2.1 h sk msg,
    hs, Option.map_some, evalWithAnswerFn_pure]
  rw [href.2.2, Selective2940.widen_compact (Selective2940HonestWire.normalized_of_sign h sk msg s hs),
    v3VerifyShortF, decide_eq_true (validShort_encodeSig s hr), decodeSig_encodeSig_base s hr,
    honest_recovers h sk msg s hs hr]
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
      36 + 2 ^ 8 * (l % 16) + 2 ^ 12 * (lf % 4096) + 2 ^ 24 * (ctr % 2 ^ 25) := by
  rw [w0WotsDigest, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h : 36 + 2 ^ 8 * (l % 16) + 2 ^ 12 * (lf % 4096) + 2 ^ 24 * (ctr % 2 ^ 25) < 2 ^ 49 := by
    omega
  exact h.trans_le (by decide : 2 ^ 49 ≤ 2 ^ 64)

private theorem wotsDomain_req (l : Fin 4) (lf ctr : Nat) (ta : BitVec 64) (cur : Node) :
    wotsDomain l (reqWotsDigest l.val lf ctr ta cur) := by
  refine ⟨tagOf_reqWotsDigest .., kindOf_reqWotsDigest .., ?_⟩
  simp only [reqWotsDigest, word0Of_qBlock1, wotsHeader_toNat]
  have hl := l.isLt
  omega

private theorem hmsg_ctr_injective (r : Node) (msg : Message) :
    Function.Injective (fun i : Fin (BGS_GM + 1) => reqHMsg i.val r msg) := by
  intro i j he
  have header (c : Nat) : (w0HMsg c).toNat = 3 + 2 ^ 8 * (c % 2 ^ 26) := by
    rw [w0HMsg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have h : 3 + 2 ^ 8 * (c % 2 ^ 26) < 2 ^ 34 := by omega
    exact h.trans_le (by decide : 2 ^ 34 ≤ 2 ^ 64)
  have hcap : BGS_GM + 1 ≤ 2 ^ 26 := by decide
  have hi : i.val < 2 ^ 26 := i.isLt.trans_le hcap
  have hj : j.val < 2 ^ 26 := j.isLt.trans_le hcap
  have h := congrArg (fun q => (word0Of q).toNat) he
  simp only [reqHMsg, word0Of_qBlock1, header, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
  exact Fin.ext (by omega)

private theorem wots_ctr_injective (l : Fin 4) (lf : Nat) (ta : BitVec 64) (cur : Node) :
    Function.Injective (fun i : Fin (htGm l + 1) => reqWotsDigest l.val lf i.val ta cur) := by
  intro i j he
  have hcap : htGm l + 1 ≤ 2 ^ 25 := by fin_cases l <;> decide
  have hi : i.val < 2 ^ 25 := i.isLt.trans_le hcap
  have hj : j.val < 2 ^ 25 := j.isLt.trans_le hcap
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
    saltNode (h (reqPrfMsg (skPrfOf sk) msg)) = saltNode (g (reqPrfMsg (skPrfOf sk) msg)) := by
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
  split_ifs with he hd hw
  · rw [bgsSkLeaf_congr agree, bgsGuard_congr agree, roots,
      agree _ (by simp [nonGrind, tagOf_reqBgsLeaf, kindOf_reqBgsLeaf])]
  · rw [bgsOwner_congr sk ta ri ow nr ns roots (d + 1) (2 * idx),
      bgsOwner_congr sk ta ri ow nr ns roots (d + 1) (2 * idx + 1),
      bgsEdge_congr agree, bgsEdge_congr agree,
      agree _ (by simp [nonGrind, tagOf_reqBgsMerge, kindOf_reqBgsMerge])]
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

/-- The number of active leaves across all trees of a hypertree layer (`419 * 2^(28 - shift)`). -/
private def layerPositions (l : Fin 4) : Nat := 419 * 2 ^ (28 - layerShift l)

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

private def accepts : Option (Fin 4) → BitVec 256 → Bool
  | none => hmsgAccept
  | some l => Digits.wotsAnswer l

private def grindDomain : Option (Fin 4) → Query → Prop
  | none => hmsgDomain
  | some l => wotsDomain l

private theorem grindDomain_not_nonGrind {k : Option (Fin 4)} {q : Query}
    (h : grindDomain k q) : ¬nonGrind q := by
  cases k with
  | none => exact fun hn => hn.1 h
  | some l => exact fun hn => hn.2 ⟨h.1, h.2.1⟩

private structure Search (k : Option (Fin 4)) where
  query : Nat → Query
  bounded : ∀ i, (query i).1 < 6
  injective : Function.Injective (fun i : Fin (trialCount k) => query i.val)
  domain : ∀ i, grindDomain k (query i)

private def ftsSearch (r : Node) (msg : Message) : Search none where
  query i := reqHMsg i r msg
  bounded _ := by change 0 < 6; decide
  injective := hmsg_ctr_injective r msg
  domain i := hmsgDomain_req i r msg

private def wotsSearch (l : Fin 4) (lf : Nat) (ta : BitVec 64) (cur : Node) : Search (some l) where
  query i := reqWotsDigest l.val lf i ta cur
  bounded _ := by change 0 < 6; decide
  injective := wots_ctr_injective l lf ta cur
  domain i := wotsDomain_req l lf i ta cur

private def ftsFor (h : Hash) (sk : SecretKey) (msg : Message) : Search none :=
  ftsSearch (saltNode (h (reqPrfMsg (skPrfOf sk) msg))) msg

private def wotsFor (h : Hash) (sk : SecretKey) (l : Fin 4) (t : Fin (layerPositions l)) :
    Search (some l) :=
  wotsSearch l (layerLeaf l t.val) (layerAddr l t.val) (childRoot h (skSeedOf sk) l t.val)

private def Search.pred {k : Option (Fin 4)} (s : Search k) (h : Hash) (i : Nat) : Bool :=
  accepts k (h (s.query i))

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

private theorem wotsFor_merge (f g : FinHash) (sk : SecretKey) (l : Fin 4)
    (t : Fin (layerPositions l)) :
    wotsFor (extend ∅ (merge nonGrind f g)) sk l t = wotsFor (extend ∅ f) sk l t := by
  unfold wotsFor
  rw [childRoot_congr (agrees_merge _ _) (skSeedOf sk) l t.val]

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
    s.ctr (extend ∅ f) = none ↔ ∀ i, accepts k (f (s.coord i)) ≠ true := by
  rw [Search.ctr, findCtr_none]
  simp only [Nat.zero_add]
  simp only [Search.pred, s.answer_eq, Bool.not_eq_true]

/-- Lower bounds on acceptance probabilities in units of one billionth. -/
private def minAccept : Option (Fin 4) → Nat
  | none => 13297
  | some l => ![19679, 13694, 16631, 13694] l

private def acceptCount : Option (Fin 4) → Nat
  | none => HMSG_ACCEPT_COUNT
  | some l => layerCount l * (3 * 2 ^ 127)

private theorem card_accepts (k : Option (Fin 4)) :
    (Finset.univ.filter (fun a => accepts k a = true)).card = acceptCount k := by
  cases k with
  | none => exact card_hmsgAccept
  | some l => exact card_wotsAnswer l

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

private theorem badProbability_le (k : Option (Fin 4)) :
    Pr[fun a => accepts k a ≠ true | ($ᵗ BitVec 256)] ≤ ENNReal.ofReal (badRate k) := by
  have hc := card_filter_not (fun a => accepts k a = true) (card_bits 256) (card_accepts k)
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

private theorem uniform_all_bad (k : Option (Fin 4)) (n : Nat) :
    Pr[fun f : Fin n → BitVec 256 => ∀ i, accepts k (f i) ≠ true | ($ᵗ (Fin n → BitVec 256))] =
      Pr[fun a => accepts k a ≠ true | ($ᵗ BitVec 256)] ^ n := by
  classical
  let e : {f : Fin n → BitVec 256 // ∀ i, accepts k (f i) ≠ true} ≃
      (Fin n → {a : BitVec 256 // accepts k a ≠ true}) :=
    ⟨fun f i => ⟨f.val i, f.property i⟩, fun g => ⟨fun i => (g i).val, fun i => (g i).property⟩,
      by intro _; rfl, by intro _; rfl⟩
  simp only [probEvent_uniformSample, ← Fintype.card_subtype]
  rw [Fintype.card_congr e, Fintype.card_pi_const, Fintype.card_pi_const, cast_div_pow]

private theorem fts_tail_real :
    badRate none ^ trialCount none ≤ 1 / (2 : ℝ) ^ (385 : Nat) := by
  have hnum : (385 : ℝ) * 0.6931471808 ≤ (trialCount none : ℝ) * (1 - badRate none) := by
    norm_num [trialCount, BGS_GM, badRate, minAccept]
  have hlog := (mul_le_mul_of_nonneg_left NumericBounds.log_two_upper.le
    (by norm_num : (0 : ℝ) ≤ 385)).trans hnum
  calc
    _ ≤ Real.exp (badRate none - 1) ^ trialCount none := by
      apply pow_le_pow_left₀ (badRate_nonneg none) _ _
      linarith [Real.add_one_le_exp (badRate none - 1)]
    _ = Real.exp ((trialCount none : ℝ) * (badRate none - 1)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-(385 : ℝ) * Real.log 2) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = _ := by
      rw [neg_mul, Real.exp_neg, show (385 : ℝ) * Real.log 2 = ((385 : Nat) : ℝ) * Real.log 2 by norm_num,
        Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]

private theorem fts_tail (s : Search none) :
    Pr[fun f => s.ctr (extend ∅ f) = none | drawTable] ≤ 1 / (2 : ENNReal) ^ (385 : Nat) := by
  simp_rw [s.ctr_none]
  change Pr[(fun g : Fin (trialCount none) → BitVec 256 => ∀ i, accepts none (g i) ≠ true) ∘
    (fun f => f ∘ s.coord) | drawTable] ≤ _
  rw [← probEvent_map, event_eq_of_law s.uniform_trials, uniform_all_bad]
  apply (pow_le_pow_left' (badProbability_le none) _).trans
  simpa only [ENNReal.ofReal_pow (badRate_nonneg none), ENNReal.ofReal_div_of_pos (by positivity :
    (0 : ℝ) < 2 ^ (385 : Nat)), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal fts_tail_real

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

/-! ### 4D Simplex HT Completeness via Block-Level Geometric MGF & Markov's Inequality -/

private def htStride (l : Fin 4) : Nat := kHt l * 32768

private theorem htTrialCount_eq (l : Fin 4) : trialCount (some l) = 82 * htStride l := by
  fin_cases l <;> decide

/-- Chunk index of a layer's search result (`82` if the entire search failed). -/
private def Search.blockCount {l : Fin 4} (s : Search (some l)) (h : Hash) : Nat :=
  match s.ctr h with
  | none => 82
  | some c => c / htStride l

/-- Number of completely-failing leading blocks of length `m` in an `n`-block array. -/
private def blockScan (accept : BitVec 256 → Bool) (m : Nat) :
    {n : Nat} → (Fin n → Fin m → BitVec 256) → Nat
  | 0, _ => 0
  | _ + 1, g =>
    if ∃ j : Fin m, accept (g 0 j) = true then 0
    else 1 + blockScan accept m (fun i => g i.succ)

private theorem findCtrAux_add (p : Nat → Bool) (a b start : Nat) :
    findCtrAux p (a + b) start =
      match findCtrAux p a start with
      | some c => some c
      | none => findCtrAux p b (start + a) := by
  induction a generalizing start with
  | zero => simp [findCtrAux]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, findCtrAux, findCtrAux]
    by_cases h : p start = true
    · simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [ih (start + 1), show start + 1 + a = start + (a + 1) by omega]

private theorem findCtrAux_block_div (p : Nat → Bool) (m : Nat) (hm : 0 < m) :
    ∀ (n k : Nat) (g : Fin n → Fin m → BitVec 256) (accept : BitVec 256 → Bool)
      (_agree : ∀ (i : Fin n) (j : Fin m), accept (g i j) = p ((k + i.val) * m + j.val)),
      (match findCtrAux p (n * m) (k * m) with
        | none => n
        | some c => c / m - k) = blockScan accept m g
  | 0, k, g, accept, _ => by simp [findCtrAux, blockScan]
  | n + 1, k, g, accept, agree => by
    rw [show (n + 1) * m = m + n * m by ring, findCtrAux_add, blockScan]
    cases h0 : findCtrAux p m (k * m) with
    | some c =>
      have ⟨hacc, hlo, hhi, _⟩ := findCtrAux_spec' p m (k * m) c h0
      have hex : ∃ j : Fin m, accept (g 0 j) = true := by
        refine ⟨⟨c - k * m, by omega⟩, ?_⟩
        rw [agree 0 ⟨c - k * m, by omega⟩]
        simpa [Nat.add_zero, show k * m + (c - k * m) = c by omega] using hacc
      rw [if_pos hex]
      have hdiv : c / m = k := by
        apply Nat.div_eq_of_lt_le hlo
        rw [Nat.succ_mul]; omega
      simp only [hdiv]
      omega
    | none =>
      have hno : ¬ ∃ j : Fin m, accept (g 0 j) = true := by
        rintro ⟨j, hj⟩
        have hfalse := (findCtr_none p m (k * m)).mp h0 j
        rw [agree 0 j] at hj
        simp at hj
        rw [hj] at hfalse
        exact Bool.false_ne_true hfalse.symm
      rw [if_neg hno, show k * m + m = (k + 1) * m by ring]
      have ih := findCtrAux_block_div p m hm n (k + 1) (fun i => g i.succ) accept (fun i j => by
        rw [agree i.succ j, Fin.val_succ, show k + 1 + i.val = k + (i.val + 1) by omega])
      cases hrest : findCtrAux p (n * m) ((k + 1) * m) with
      | none =>
        rw [hrest] at ih
        simp only at ih ⊢
        omega
      | some c =>
        rw [hrest] at ih
        have ⟨_, hlo, _, _⟩ := findCtrAux_spec' p (n * m) ((k + 1) * m) c hrest
        have hge : k + 1 ≤ c / m := (Nat.le_div_iff_mul_le hm).mpr hlo
        simp only at ih ⊢
        omega

private def blockEquiv (n m : Nat) (hm : 0 < m) : (Fin n × Fin m) ≃ Fin (n * m) where
  toFun p := ⟨p.1.val * m + p.2.val, by
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    have : (p.1.val + 1) * m ≤ n * m := Nat.mul_le_mul_right m h1
    rw [Nat.add_mul, Nat.one_mul] at this
    omega⟩
  invFun x := (⟨x.val / m, (Nat.div_lt_iff_lt_mul hm).mpr x.isLt⟩, ⟨x.val % m, Nat.mod_lt _ hm⟩)
  left_inv p := by
    ext
    · dsimp only
      rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · dsimp only
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv x := by
    ext
    dsimp only
    rw [Nat.mul_comm, Nat.div_add_mod]

private def blocksEquiv (n m : Nat) (hm : 0 < m) :
    (Fin (n * m) → BitVec 256) ≃ (Fin n → Fin m → BitVec 256) where
  toFun f i j := f (blockEquiv n m hm (i, j))
  invFun g x := g (blockEquiv n m hm |>.symm x).1 (blockEquiv n m hm |>.symm x).2
  left_inv f := by funext x; simp
  right_inv g := by funext i j; simp

private def blockHeadTail (n m : Nat) :
    (Fin m → BitVec 256) × (Fin n → Fin m → BitVec 256) ≃ (Fin (n + 1) → Fin m → BitVec 256) where
  toFun x := Fin.cons x.1 x.2
  invFun g := (g 0, fun i => g i.succ)
  left_inv _ := by simp
  right_inv g := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- Rational upper bounds `r_l` on single-block failure probability `(1 - p_l)^{stride_l}` (units of 10⁻⁴). -/
private def rBoundNum : Fin 4 → Nat
  | ⟨0, _⟩ => 1996
  | ⟨1, _⟩ => 1860
  | ⟨2, _⟩ => 1951
  | ⟨3, _⟩ => 2080

private noncomputable def rBound (l : Fin 4) : ℝ := (rBoundNum l : ℝ) / 10000

private theorem rBound_nonneg (l : Fin 4) : 0 ≤ rBound l := by unfold rBound; positivity

private theorem block_bad_real (l : Fin 4) :
    badRate (some l) ^ htStride l ≤ rBound l := by
  have hx : 0 ≤ (htStride l : ℝ) * (1 - badRate (some l)) := by
    fin_cases l <;> norm_num [htStride, kHt, badRate, minAccept]
  have htaylor : (1 / rBound l) ≤ Real.exp ((htStride l : ℝ) * (1 - badRate (some l))) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg hx 8)
    fin_cases l <;>
      norm_num [rBound, rBoundNum, htStride, kHt, badRate, minAccept,
        Finset.sum_range_succ, Nat.factorial]
  have hrpos : 0 < rBound l := by fin_cases l <;> norm_num [rBound, rBoundNum]
  calc
    badRate (some l) ^ htStride l
      ≤ Real.exp (badRate (some l) - 1) ^ htStride l := by
        apply pow_le_pow_left₀ (badRate_nonneg (some l)) _ _
        linarith [Real.add_one_le_exp (badRate (some l) - 1)]
    _ = Real.exp (-((htStride l : ℝ) * (1 - badRate (some l)))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ = (Real.exp ((htStride l : ℝ) * (1 - badRate (some l))))⁻¹ := Real.exp_neg _
    _ ≤ (1 / rBound l)⁻¹ := inv_anti₀ (div_pos one_pos hrpos) htaylor
    _ = rBound l := by rw [one_div, inv_inv]

private noncomputable def markovZ : ENNReal := ENNReal.ofReal (47 / 10)

private def htBlockCapNum : Fin 4 → Nat
  | ⟨0, _⟩ => 130
  | ⟨1, _⟩ => 65
  | ⟨2, _⟩ => 97
  | ⟨3, _⟩ => 354

private noncomputable def htBlockCap (l : Fin 4) : ENNReal :=
  ENNReal.ofReal ((htBlockCapNum l : ℝ) / 10)

private theorem htBlockCap_ge_one (l : Fin 4) : 1 ≤ htBlockCap l := by
  rw [htBlockCap, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  fin_cases l <;> norm_num [htBlockCapNum]

private theorem block_fixed_point (l : Fin 4) :
    1 + ENNReal.ofReal (rBound l) * (markovZ * htBlockCap l) ≤
      htBlockCap l + ENNReal.ofReal (rBound l) := by
  unfold markovZ htBlockCap
  rw [← ENNReal.ofReal_one,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 47 / 10),
    ← ENNReal.ofReal_mul (rBound_nonneg l),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (mul_nonneg (rBound_nonneg l) (by positivity)),
    ← ENNReal.ofReal_add (by positivity) (rBound_nonneg l)]
  apply ENNReal.ofReal_le_ofReal
  fin_cases l <;> norm_num [rBound, rBoundNum, htBlockCapNum]

private theorem block_fixed_point' (l : Fin 4) (bad : ENNReal)
    (hbad : bad ≤ ENNReal.ofReal (rBound l)) (good : ENNReal) (hmass : good + bad = 1) :
    good + bad * (markovZ * htBlockCap l) ≤ htBlockCap l := by
  have hle : (1 : ENNReal) ≤ markovZ * htBlockCap l := by
    have hz : (1 : ENNReal) ≤ markovZ := by
      rw [markovZ, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
    simpa using mul_le_mul' hz (htBlockCap_ge_one l)
  have h1 : good + bad * (markovZ * htBlockCap l) =
      1 + bad * (markovZ * htBlockCap l - 1) := by
    have hsplit : bad * (markovZ * htBlockCap l) = bad + bad * (markovZ * htBlockCap l - 1) := by
      rw [← mul_one_add, add_tsub_cancel_of_le hle]
    rw [hsplit, ← add_assoc, hmass]
  have h2 : ENNReal.ofReal (rBound l) * (markovZ * htBlockCap l - 1) + ENNReal.ofReal (rBound l) =
      ENNReal.ofReal (rBound l) * (markovZ * htBlockCap l) := by
    rw [add_comm, ← mul_one_add, add_tsub_cancel_of_le hle]
  have h3 : 1 + ENNReal.ofReal (rBound l) * (markovZ * htBlockCap l - 1) ≤ htBlockCap l := by
    have hfp := block_fixed_point l
    rw [← h2, ← add_assoc] at hfp
    have hfin : ENNReal.ofReal (rBound l) ≠ ⊤ := ENNReal.ofReal_ne_top
    exact (ENNReal.add_le_add_iff_right hfin).mp hfp
  rw [h1]
  exact (add_le_add le_rfl (mul_le_mul_left hbad _)).trans h3

private theorem blockScan_moment (l : Fin 4) (n : Nat) :
    expectedValue ($ᵗ (Fin n → Fin (htStride l) → BitVec 256))
      (fun g => markovZ ^ blockScan (accepts (some l)) (htStride l) g) ≤ htBlockCap l := by
  classical
  induction n with
  | zero =>
    apply expectedValue_le_of_le
    intro _
    simpa [blockScan] using htBlockCap_ge_one l
  | succ n ih =>
    rw [expectation_eq_of_law (uniform_pair_equiv (blockHeadTail n (htStride l))).symm,
      expectation_bind]
    let p : ProbComp (Fin (htStride l) → BitVec 256) := $ᵗ (Fin (htStride l) → BitVec 256)
    let good (b : Fin (htStride l) → BitVec 256) : Prop :=
      ∃ j : Fin (htStride l), accepts (some l) (b j) = true
    let bad : ENNReal := Pr[fun b => ¬good b | p]
    have hmass : Pr[good | p] + bad = 1 := by
      simpa only [p, probFailure_uniformSample, tsub_zero] using probEvent_compl p good
    have hbad : bad ≤ ENNReal.ofReal (rBound l) := by
      have hneg : (fun b => ¬good b) = (fun b => ∀ j : Fin (htStride l), accepts (some l) (b j) ≠ true) := by
        funext b; exact propext not_exists
      change Pr[fun b => ¬good b | p] ≤ _
      rw [hneg, uniform_all_bad]
      exact (pow_le_pow_left' (badProbability_le (some l)) _).trans
        (by rw [← ENNReal.ofReal_pow (badRate_nonneg (some l))]; exact ENNReal.ofReal_le_ofReal (block_bad_real l))
    calc
      _ ≤ expectedValue p (fun b => if good b then 1 else markovZ * htBlockCap l) := by
        apply expectedValue_mono
        intro b
        rw [expectation_bind]
        simp only [expectation_pure, blockHeadTail, Equiv.coe_fn_mk, blockScan,
          Fin.cons_zero, Fin.cons_succ]
        by_cases hb : good b
        · rw [if_pos hb]
          apply expectedValue_le_of_le
          intro g
          simp [show ∃ j : Fin (htStride l), accepts (some l) (b j) = true from hb]
        · rw [if_neg hb]
          have he : ∀ g : Fin n → Fin (htStride l) → BitVec 256,
              markovZ ^ (if ∃ j, accepts (some l) (b j) = true then 0
                else 1 + blockScan (accepts (some l)) (htStride l) g) =
              markovZ ^ blockScan (accepts (some l)) (htStride l) g * markovZ := by
            intro g
            rw [if_neg hb, pow_add, pow_one, mul_comm markovZ]
          simp_rw [he]
          rw [expectedValue_mul_const, mul_comm markovZ]
          exact mul_le_mul_left ih _
      _ = Pr[good | p] * 1 + bad * (markovZ * htBlockCap l) := expectation_if p good _ _
      _ = Pr[good | p] + bad * (markovZ * htBlockCap l) := by rw [mul_one]
      _ ≤ htBlockCap l := block_fixed_point' l bad hbad (Pr[good | p]) hmass

private theorem ht_block_moment {l : Fin 4} (s : Search (some l)) :
    expectedValue drawTable (fun f => markovZ ^ s.blockCount (extend ∅ f)) ≤ htBlockCap l := by
  have hm : 0 < htStride l := by fin_cases l <;> decide
  have htr : trialCount (some l) = 82 * htStride l := htTrialCount_eq l
  let e1 : (Fin (trialCount (some l)) → BitVec 256) ≃ (Fin (82 * htStride l) → BitVec 256) :=
    Equiv.arrowCongr (finCongr htr) (Equiv.refl _)
  let e : (Fin (trialCount (some l)) → BitVec 256) ≃ (Fin 82 → Fin (htStride l) → BitVec 256) :=
    e1.trans (blocksEquiv 82 (htStride l) hm)
  have hlaw : 𝒮[(fun f => e (f ∘ s.coord)) <$> drawTable] =
      𝒮[$ᵗ (Fin 82 → Fin (htStride l) → BitVec 256)] := by
    have h1 : (fun f => e (f ∘ s.coord)) <$> drawTable = e <$> ((fun f => f ∘ s.coord) <$> drawTable) := by
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    rw [h1, evalSPMF_map, s.uniform_trials, ← evalSPMF_map]
    exact evalSPMF_map_bijective_uniform_cross _ e e.bijective
  have heq (f : FinHash) : blockScan (accepts (some l)) (htStride l) (e (f ∘ s.coord)) =
      s.blockCount (extend ∅ f) := by
    have hb := findCtrAux_block_div (s.pred (extend ∅ f)) (htStride l) hm 82 0
      (e (f ∘ s.coord)) (accepts (some l)) (fun i j => by
        simp only [e, e1, blocksEquiv, blockEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply,
          Equiv.coe_fn_mk, Equiv.refl_apply, finCongr_symm, finCongr_apply, Function.comp_apply,
          Search.pred]
        have hlt82 : i.val * htStride l + j.val < 82 * htStride l := by
          have h1 := i.isLt; have h2 := j.isLt
          have hmul : (i.val + 1) * htStride l ≤ 82 * htStride l := Nat.mul_le_mul_right _ h1
          rw [Nat.add_mul, Nat.one_mul] at hmul
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h2 _) hmul
        have ha : extend ∅ f (s.query ((0 + i.val) * htStride l + j.val)) =
            f (s.coord ((finCongr htr).symm ⟨i.val * htStride l + j.val, hlt82⟩)) := by
          rw [Nat.zero_add]
          simpa [finCongr] using
            s.answer_eq f ((finCongr htr).symm ⟨i.val * htStride l + j.val, hlt82⟩)
        exact congrArg (accepts (some l)) ha.symm)
    rw [Nat.zero_mul] at hb
    have hsub : ∀ n : Nat, n = 82 * htStride l →
        (match findCtrAux (s.pred (extend ∅ f)) n 0 with
          | none => 82
          | some c => c / htStride l) =
        blockScan (accepts (some l)) (htStride l) (e (f ∘ s.coord)) := by
      intro n hn
      subst hn
      rw [← hb]
      cases findCtrAux (s.pred (extend ∅ f)) (82 * htStride l) 0 <;> simp
    exact (hsub (trialCount (some l)) htr).symm
  simp_rw [← heq]
  change expectedValue drawTable
    ((fun g => markovZ ^ blockScan (accepts (some l)) (htStride l) g) ∘ (fun f => e (f ∘ s.coord))) ≤ _
  rw [← expectation_map, expectation_eq_of_law hlaw]
  exact blockScan_moment l 82

private theorem markov_pow {A : Type} (p : ProbComp A) (X : A → Nat) (c : ENNReal)
    (hc : 1 ≤ c) (hc0 : c ≠ 0) (hc_top : c ≠ ⊤) (N : Nat) :
    Pr[fun a => N ≤ X a | p] ≤ expectedValue p (fun a => c ^ X a) / c ^ N := by
  classical
  have hmul : c ^ N * Pr[fun a => N ≤ X a | p] ≤ expectedValue p (fun a => c ^ X a) := by
    calc
      c ^ N * Pr[fun a => N ≤ X a | p]
        = expectedValue p (fun a => if N ≤ X a then c ^ N else 0) := by
          have he (a : A) : (if N ≤ X a then c ^ N else 0) = (if N ≤ X a then 1 else 0) * c ^ N := by
            by_cases h : N ≤ X a <;> simp [h]
          simp_rw [he]
          rw [expectedValue_mul_const, expectedValue_ite_one, mul_comm]
      _ ≤ expectedValue p (fun a => c ^ X a) := by
          apply expectedValue_mono
          intro a
          by_cases h : N ≤ X a
          · rw [if_pos h]
            exact pow_right_mono₀ hc h
          · rw [if_neg h]; exact bot_le
  rw [ENNReal.le_div_iff_mul_le (.inl (pow_ne_zero N hc0)) (.inl (ENNReal.pow_ne_top hc_top)), mul_comm]
  exact hmul

set_option maxRecDepth 8192 in
private theorem ht_simplex_numeric :
    (∏ l : Fin 4, htBlockCap l) / markovZ ^ 82 ≤ 1 / (2 : ENNReal) ^ (166 : Nat) := by
  have hreal :
      (((130 : ℝ) / 10) * (65 / 10) * (97 / 10) * (354 / 10)) * (2 : ℝ) ^ (166 : Nat) ≤
        ((47 : ℝ) / 10) ^ (82 : Nat) := by
    norm_num
  have hr := ENNReal.ofReal_le_ofReal hreal
  simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_div_of_pos,
    ENNReal.ofReal_pow, ENNReal.ofReal_ofNat] at hr
  rw [Fin.prod_univ_four]
  have hz0 : markovZ ^ 82 ≠ 0 := pow_ne_zero 82 (by
    unfold markovZ; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
  have hzT : markovZ ^ 82 ≠ ⊤ := ENNReal.pow_ne_top (by unfold markovZ; exact ENNReal.ofReal_ne_top)
  rw [ENNReal.div_le_iff hz0 hzT, ← ENNReal.mul_div_right_comm,
    ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness)), one_mul]
  simpa only [htBlockCap, htBlockCapNum, markovZ, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 47 / 10),
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 10), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_natCast, Nat.cast_ofNat, Fin.isValue] using hr

private theorem ht_product_block_moment (h : Hash) (sk : SecretKey) (t : Fin HT_TOTAL_TREES) :
    expectedValue drawTable (fun b =>
      ∏ l : Fin 4, markovZ ^ (wotsFor h sk l (layerIndex l t)).blockCount (extend ∅ b)) ≤
      ∏ l : Fin 4, htBlockCap l := by
  classical
  let v (l : Fin 4) (f : FinHash) :=
    markovZ ^ (wotsFor h sk l (layerIndex l t)).blockCount (extend ∅ f)
  have own (l : Fin 4) (f g : FinHash) : v l (merge (wotsDomain l) f g) = v l f := by
    unfold v Search.blockCount Search.ctr
    rw [Search.pred_congr _ (g := extend ∅ f) (by
      intro q hq
      change wotsDomain l q at hq
      simp [answer_merge, hq])]
  have other {l m : Fin 4} (ne : m ≠ l) (f g : FinHash) :
      v m (merge (wotsDomain l) f g) = v m g := by
    unfold v Search.blockCount Search.ctr
    rw [Search.pred_congr _ (g := extend ∅ g) (by
      intro q hq
      simp [answer_merge, wots_disjoint ne hq])]
  suffices ∀ I : Finset (Fin 4), expectedValue drawTable (fun f => ∏ l ∈ I, v l f) ≤
      ∏ l ∈ I, htBlockCap l from this Finset.univ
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
      _ ≤ _ := mul_le_mul' (ht_block_moment (wotsFor h sk l (layerIndex l t))) ih

private theorem ht_tree_tail (h : Hash) (sk : SecretKey) (t : Fin HT_TOTAL_TREES) :
    Pr[fun g => 82 ≤ ∑ l : Fin 4, (wotsFor h sk l (layerIndex l t)).blockCount (extend ∅ g) |
      drawTable] ≤ 1 / (2 : ENNReal) ^ (166 : Nat) := by
  have hz1 : 1 ≤ markovZ := by
    rw [markovZ, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hz0 : markovZ ≠ 0 := by
    unfold markovZ; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hzT : markovZ ≠ ⊤ := by unfold markovZ; exact ENNReal.ofReal_ne_top
  refine (markov_pow drawTable _ markovZ hz1 hz0 hzT 82).trans ?_
  have hprod (g : FinHash) :
      markovZ ^ ∑ l : Fin 4, (wotsFor h sk l (layerIndex l t)).blockCount (extend ∅ g) =
        ∏ l : Fin 4, markovZ ^ (wotsFor h sk l (layerIndex l t)).blockCount (extend ∅ g) :=
    (Finset.prod_pow_eq_pow_sum _ _ _).symm
  simp_rw [hprod]
  exact (ENNReal.div_le_div_right (ht_product_block_moment h sk t) _).trans ht_simplex_numeric

private def signingFailure (h : Hash) (sk : SecretKey) : Prop :=
  (∃ msg, (ftsFor h sk msg).ctr h = none) ∨
    (∃ t : Fin HT_TOTAL_TREES, 82 ≤ ∑ l : Fin 4, (wotsFor h sk l (layerIndex l t)).blockCount h)

private theorem conditional_failure (sk : SecretKey) (f : FinHash) :
    Pr[fun g => signingFailure (extend ∅ (merge nonGrind f g)) sk | drawTable] ≤
      1 / (2 : ENNReal) ^ (128 : Nat) := by
  let fts : FinHash → Prop := fun g => ∃ msg, (ftsFor (extend ∅ f) sk msg).ctr (extend ∅ g) = none
  let ht : FinHash → Prop := fun g =>
    ∃ t : Fin HT_TOTAL_TREES, 82 ≤ ∑ l : Fin 4,
      (wotsFor (extend ∅ f) sk l (layerIndex l t)).blockCount (extend ∅ g)
  have he : (fun g => signingFailure (extend ∅ (merge nonGrind f g)) sk) =
      fun g => fts g ∨ ht g := by
    funext g
    simp only [signingFailure, fts, ht, ftsFor_merge, wotsFor_merge, Search.blockCount, Search.ctr,
      Search.pred_merge_nonGrind]
  rw [he]
  have hfts : Pr[fts | drawTable] ≤ 1 / (2 : ENNReal) ^ (129 : Nat) := by
    refine (finite_union (fun msg g => (ftsFor (extend ∅ f) sk msg).ctr (extend ∅ g) = none)
      _ (fun _ => Iff.rfl) _ (fun msg => fts_tail (ftsFor (extend ∅ f) sk msg))).trans ?_
    have hc : (Fintype.card Message : ENNReal) ≤ 2 ^ (256 : Nat) := by
      exact_mod_cast (card_bits 256).le
    exact (mul_le_mul' hc le_rfl).trans (dyadic_union 256 385 129 (by decide))
  have hht : Pr[ht | drawTable] ≤ 1 / (2 : ENNReal) ^ (129 : Nat) := by
    refine (finite_union
      (fun t g => 82 ≤ ∑ l : Fin 4, (wotsFor (extend ∅ f) sk l (layerIndex l t)).blockCount (extend ∅ g))
      _ (fun _ => Iff.rfl) _ (fun t => ht_tree_tail (extend ∅ f) sk t)).trans ?_
    have hc : (Fintype.card (Fin HT_TOTAL_TREES) : ENNReal) ≤ 2 ^ (37 : Nat) := by
      rw [Fintype.card_fin]; exact_mod_cast (by decide : HT_TOTAL_TREES ≤ 2 ^ 37)
    exact (mul_le_mul' hc le_rfl).trans (dyadic_union 37 166 129 (by decide))
  refine (probEvent_or_le drawTable fts ht).trans ((add_le_add hfts hht).trans ?_)
  rw [← two_mul]
  simpa only [pow_one] using dyadic_union 1 129 128 (by decide)

private theorem any_signing_failure (sk : SecretKey) :
    Pr[fun f => signingFailure (extend ∅ f) sk | drawTable] ≤ FAILURE := by
  refine (event_merge nonGrind _ _ (conditional_failure sk)).trans ?_
  simpa only [pow_zero, one_mul, FAILURE] using dyadic_union 0 128 128 (by decide)

private theorem findWotsCtr_eq (h : Hash) (sk : SecretKey) (t : Fin HT_TOTAL_TREES) (l : Fin 4) :
    findWotsCtrF h l (htLeafIdx t.val l) (htTreeAddr t.val l)
        (childRoot h (skSeedOf sk) l (layerIndex l t).val) =
      (wotsFor h sk l (layerIndex l t)).ctr h := by
  rw [layer_leaf_eq, layer_addr_eq]
  rfl

private theorem sign_layer_succeeds (h : Hash) (sk : SecretKey) (t : Fin HT_TOTAL_TREES) (l : Fin 4)
    (hlt : (wotsFor h sk l (layerIndex l t)).blockCount h < 82) :
    ∃ sig, v3SignHtLayerF h (skSeedOf sk) t.val l
        (childRoot h (skSeedOf sk) l (layerIndex l t).val) =
      some (sig, xmssRootF h (skSeedOf sk) l (htTreeAddr t.val l)) ∧
      sig.ctr.toNat / htStride l = (wotsFor h sk l (layerIndex l t)).blockCount h := by
  unfold Search.blockCount at hlt ⊢
  cases hc : (wotsFor h sk l (layerIndex l t)).ctr h with
  | none => rw [hc] at hlt; simp at hlt
  | some c =>
    have hb := (findCtrAux_spec' _ _ 0 c hc).2.2.1
    have hcap : c < 2 ^ htCtrBits l := by
      have : trialCount (some l) ≤ 2 ^ htCtrBits l := by fin_cases l <;> decide
      omega
    unfold v3SignHtLayerF
    dsimp only [Bind.bind, Option.bind, Pure.pure]
    rw [(findWotsCtr_eq h sk t l).trans hc]
    refine ⟨_, rfl, ?_⟩
    change (BitVec.ofNat (htCtrBits l) c).toNat / htStride l = c / htStride l
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap]

private theorem sign_succeeds (h : Hash) (sk : SecretKey) (msg : Message)
    (ok : ¬signingFailure h sk) : ∃ s, v3SignStructF h sk msg = some s ∧ InRange s := by
  let r := saltNode (h (reqPrfMsg (skPrfOf sk) msg))
  have hfts_ne : (ftsFor h sk msg).ctr h ≠ none := fun hn => ok (Or.inl ⟨msg, hn⟩)
  cases hc : (ftsFor h sk msg).ctr h with
  | none => exact (hfts_ne hc).elim
  | some ctr =>
    have hctr_lt : ctr < ftsCap := by
      have hb := (findCtrAux_spec' _ _ 0 ctr hc).2.2.1
      change ctr < 0 + (BGS_GM + 1) at hb
      unfold ftsCap BGS_GM at *; omega
    change findFtsCtrF h r msg = some ctr at hc
    let t := (decodeHMsg (h (reqHMsg ctr r msg))).treeIdx
    have hsum_le : ∑ l : Fin 4, (wotsFor h sk l (layerIndex l t)).blockCount h ≤ 81 := by
      by_contra hgt
      exact ok (Or.inr ⟨t, by omega⟩)
    rw [Fin.sum_univ_four] at hsum_le
    change (wotsFor h sk ⟨0, by decide⟩ (layerIndex ⟨0, by decide⟩ t)).blockCount h +
        (wotsFor h sk ⟨1, by decide⟩ (layerIndex ⟨1, by decide⟩ t)).blockCount h +
        (wotsFor h sk ⟨2, by decide⟩ (layerIndex ⟨2, by decide⟩ t)).blockCount h +
        (wotsFor h sk ⟨3, by decide⟩ (layerIndex ⟨3, by decide⟩ t)).blockCount h ≤ 81 at hsum_le
    obtain ⟨s0, h0, d0⟩ := sign_layer_succeeds h sk t ⟨0, by decide⟩ (by omega)
    obtain ⟨s1, h1, d1⟩ := sign_layer_succeeds h sk t ⟨1, by decide⟩ (by omega)
    obtain ⟨s2, h2, d2⟩ := sign_layer_succeeds h sk t ⟨2, by decide⟩ (by omega)
    obtain ⟨s3, h3, d3⟩ := sign_layer_succeeds h sk t ⟨3, by decide⟩ (by omega)
    have h0' : v3SignHtLayerF h (skSeedOf sk) t.val ⟨0, by decide⟩ (bgsRootF h (skSeedOf sk) (BitVec.ofNat 64 t.val)) =
        some (s0, xmssRootF h (skSeedOf sk) ⟨0, by decide⟩ (htTreeAddr t.val ⟨0, by decide⟩)) := by
      simpa only [childRoot, layerIndex, layerShift, pow_zero, Nat.div_one] using h0
    have h1' : v3SignHtLayerF h (skSeedOf sk) t.val ⟨1, by decide⟩ (xmssRootF h (skSeedOf sk) ⟨0, by decide⟩ (htTreeAddr t.val ⟨0, by decide⟩)) =
        some (s1, xmssRootF h (skSeedOf sk) ⟨1, by decide⟩ (htTreeAddr t.val ⟨1, by decide⟩)) := h1
    have h2' : v3SignHtLayerF h (skSeedOf sk) t.val ⟨2, by decide⟩ (xmssRootF h (skSeedOf sk) ⟨1, by decide⟩ (htTreeAddr t.val ⟨1, by decide⟩)) =
        some (s2, xmssRootF h (skSeedOf sk) ⟨2, by decide⟩ (htTreeAddr t.val ⟨2, by decide⟩)) := h2
    have h3' : v3SignHtLayerF h (skSeedOf sk) t.val ⟨3, by decide⟩ (xmssRootF h (skSeedOf sk) ⟨2, by decide⟩ (htTreeAddr t.val ⟨2, by decide⟩)) =
        some (s3, xmssRootF h (skSeedOf sk) ⟨3, by decide⟩ (htTreeAddr t.val ⟨3, by decide⟩)) := h3
    unfold v3SignStructF
    dsimp only [Bind.bind, Option.bind, Pure.pure]
    rw [show findFtsCtrF h (saltNode (h (reqPrfMsg (skPrfOf sk) msg))) msg = some ctr from hc]
    simp only
    dsimp only [t, r] at h0' h1' h2' h3'
    simp only [h0', h1', h2', h3']
    refine ⟨_, rfl, ?_, ?_⟩
    · change (BitVec.ofNat 26 ctr).toNat < 10 * 2097152
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold ftsCap at hctr_lt; omega)]
      exact hctr_lt
    · change s0.ctr.toNat / (6 * 32768) + s1.ctr.toNat / (9 * 32768) +
          s2.ctr.toNat / (7 * 32768) + s3.ctr.toNat / (9 * 32768) ≤ 81
      change s0.ctr.toNat / (6 * 32768) = _ at d0
      change s1.ctr.toNat / (9 * 32768) = _ at d1
      change s2.ctr.toNat / (7 * 32768) = _ at d2
      change s3.ctr.toNat / (9 * 32768) = _ at d3
      omega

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
  obtain ⟨s, hs, hr⟩ := sign_succeeds (extend ∅ f) sk msg hn
  exact honest_success href _ sk msg s hs hr

/-! ### Signing & Keygen Compression Moment Budgets -/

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
  | none => 2866
  | some l => ![1772, 2760, 2167, 2760] l

private noncomputable def extraCap (k : Option (Fin 4)) : ENNReal :=
  ENNReal.ofReal ((momentExtra k : ℝ) / 10000)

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

private theorem scan_moment (k : Option (Fin 4)) (n : Nat) :
    expectedValue ($ᵗ (Fin n → BitVec 256)) (fun g => stepBase ^ scan (accepts k) g) ≤ momentCap k := by
  induction n with
  | zero =>
    apply expectedValue_le_of_le
    intro g
    simp [scan, momentCap]
  | succ n ih =>
    rw [expectation_eq_of_law (uniform_pair_equiv (headTail n)).symm, expectation_bind]
    let p : ProbComp (BitVec 256) := $ᵗ BitVec 256
    let good (a : BitVec 256) : Prop := accepts k a = true
    let bad : ENNReal := Pr[fun a => ¬good a | p]
    have hmass : Pr[good | p] + bad = 1 := by
      simpa only [p, probFailure_uniformSample, tsub_zero] using probEvent_compl p good
    have hbad : bad ≤ ENNReal.ofReal (badRate k) := badProbability_le k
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
          simp [show accepts k a = true from ha]
        · rw [if_neg ha]
          have he : ∀ g : Fin n → BitVec 256,
              stepBase ^ (if accepts k a = true then 1 else 1 + scan (accepts k) g) =
                stepBase ^ scan (accepts k) g * stepBase := by
            intro g
            rw [if_neg (show ¬accepts k a = true from ha), pow_add, pow_one, mul_comm stepBase]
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
  have he (f : FinHash) : scan (accepts k) (f ∘ s.coord) = s.steps (extend ∅ f) := by
    apply scan_eq_steps
    intro i
    rw [Nat.zero_add, Search.pred, s.answer_eq]
    rfl
  simp_rw [← he]
  change expectedValue drawTable ((fun g => stepBase ^ scan (accepts k) g) ∘
    (fun f => f ∘ s.coord)) ≤ _
  rw [← expectation_map, expectation_eq_of_law s.uniform_trials]
  exact scan_moment k _

private noncomputable def signExponent (count : Nat) : ℝ :=
  (COMPRESSION_TAIL_PARAMETER : ℝ) * count / BUDGET_SIGN

private noncomputable def detMoment : ENNReal := (2 : ENNReal) ^ signExponent SIGN_DET_COMPS

private theorem step_rpow_le : (2 : ENNReal) ^ signExponent 1 ≤ stepBase := by
  have he : (2 : ℝ) ^ ((16 : ℝ) / 3744996) ≤ 100000296145 / 100000000000 := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    calc
      _ ≤ Real.exp (0.6931471808 * (16 / 3744996)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right NumericBounds.log_two_upper.le (by norm_num))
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

private theorem detMoment_bound : detMoment ≤ ENNReal.ofReal ((2 : ℝ) ^ (14 : Nat) * (1324 / 1000)) := by
  have hsmall : Real.exp (280 / 1000) ≤ 1324 / 1000 := by
    refine (Real.exp_bound' (x := 280 / 1000) (by norm_num) (by norm_num) (n := 5) (by decide)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hfrac : Real.log 2 * ((16 : ℝ) * 3371238 / 3744996 - 14) ≤ 280 / 1000 := by
    refine (mul_le_mul_of_nonneg_right NumericBounds.log_two_upper.le (by norm_num)).trans ?_
    norm_num
  have he : (2 : ℝ) ^ ((16 : ℝ) * 3371238 / 3744996) ≤ (2 : ℝ) ^ (14 : Nat) * (1324 / 1000) := by
    have hs : (16 : ℝ) * 3371238 / 3744996 = (14 : ℝ) + ((16 : ℝ) * 3371238 / 3744996 - 14) := by ring
    rw [hs, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (2 : ℝ) ^ (14 : ℝ) = (2 : ℝ) ^ (14 : Nat) from Real.rpow_natCast _ _,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hfrac).trans hsmall) (by positivity)
  simpa only [detMoment, signExponent, COMPRESSION_TAIL_PARAMETER, SIGN_DET_COMPS, BUDGET_SIGN,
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
      findCtrSteps (fun ctr =>
        Digits.wotsAnswer l (h (reqWotsDigest l.val (htLeafIdx t.val l) ctr (htTreeAddr t.val l)
          (childRoot h (skSeedOf sk) l (layerIndex l t).val)))) (htGm l + 1) 0 := by
  rw [layer_leaf_eq, layer_addr_eq]
  rfl

attribute [local irreducible] findCtrSteps

private theorem signCompBound_le_searches (h : Hash) (sk : SecretKey) (msg : Message) :
    let s := ftsFor h sk msg
    signCompBoundF h sk msg ≤ SIGN_DET_COMPS +
      (s.steps h + ∑ l : Fin 4, (wotsFor h sk l (layerIndex l (ftsTree s h))).steps h) := by
  let s := ftsFor h sk msg
  change signCompBoundF h sk msg ≤ SIGN_DET_COMPS +
    (s.steps h + ∑ l : Fin 4, (wotsFor h sk l (layerIndex l (ftsTree s h))).steps h)
  unfold signCompBoundF
  dsimp only
  rw [show findFtsCtrF h (saltNode (h (reqPrfMsg (skPrfOf sk) msg))) msg = s.ctr h from rfl]
  cases hc : s.ctr h with
  | none =>
    change 1 + s.steps h ≤ _
    exact (Nat.add_le_add_right (by decide : 1 ≤ SIGN_DET_COMPS) _).trans
      (Nat.add_le_add_left (Nat.le_add_right _ _) _)
  | some ctr =>
    let t := (decodeHMsg (h (reqHMsg ctr (saltNode (h (reqPrfMsg (skPrfOf sk) msg))) msg))).treeIdx
    have ht : ftsTree s h = t := by rw [ftsTree, hc]; rfl
    rw [ht, Fin.sum_univ_four]
    let steps (l : Fin 4) := (wotsFor h sk l (layerIndex l t)).steps h
    change _ ≤ SIGN_DET_COMPS + (s.steps h +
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
        findCtrSteps (fun ctr => hmsgAccept (h (reqHMsg ctr (saltNode (h (reqPrfMsg (skPrfOf sk) msg))) msg)))
          (BGS_GM + 1) 0 := rfl
    dsimp only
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
    signCompBoundF (extend ∅ (merge nonGrind f (merge hmsgDomain a b))) sk msg ≤
      SIGN_DET_COMPS + (s.steps (extend ∅ a) +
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
  change signCompBoundF full sk msg ≤ _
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
      ((1 + 2866 / 10000 : ℝ) * ((1 + 1772 / 10000) * (1 + 2760 / 10000) *
        (1 + 2167 / 10000) * (1 + 2760 / 10000))) * (2 ^ (14 : Nat) * (1324 / 1000)) ≤ 2 ^ (16 : Nat) := by
    norm_num
  have hr := ENNReal.ofReal_le_ofReal hreal
  simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_add, ENNReal.ofReal_one,
    ENNReal.ofReal_pow, ENNReal.ofReal_ofNat] at hr
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ (14 : Nat)),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  rw [Fin.prod_univ_four]
  exact hr

private theorem signing_moment (sk : SecretKey) (msg : Message) :
    expectedValue drawTable (fun f => (2 : ENNReal) ^ signExponent (signCompBoundF (extend ∅ f) sk msg)) ≤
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
    (evalWithAnswerFn h (Images.submission.honest sk msg)).compressions .sign ≤ signCompBoundF h sk msg := by
  simp only [Submission.honest, evalWithAnswerFn_bind, href.1 h sk]
  split <;> simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    Function.update_apply, reduceCtorEq, ↓reduceIte]
  all_goals exact hcomp.2 h sk msg

attribute [local irreducible] signCompBoundF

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
