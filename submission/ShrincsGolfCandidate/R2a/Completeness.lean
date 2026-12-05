import ShrincsGolf
import ShrincsGolfCandidate.R2a.Images
import ShrincsGolfCandidate.R2a.BgsCode
import ShrincsGolfCandidate.R2a.Digits
import ShrincsGolfCandidate.R2a.DigitsCarry
import ShrincsGolfCandidate.R2a.Requests
import ShrincsGolfCandidate.R2a.Spec
import ShrincsGolfCandidate.R2a.SecCodec
import ShrincsGolfCandidate.R2a.CarryFacts
import ShrincsGolfCandidate.R2a.WireIface
import ShrincsGolfCandidate.R2a.R2aRates
import ShrincsGolfCandidate.V3.R2aSigRound
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# R2a Completeness and Eager-Oracle Grinding Infrastructure (`S = 2921 B`)

Ports the V3 eager-oracle completeness proof to the R2a specification (`R2a.Spec`) and the
frozen-v3 2921-byte wire codec (`V3.R2aSigRound.wireCodec`):

- 7-block query bound (`q.1 < 7`, for the 23-lane layer-3 `WOTS_COMPRESS`).
- Raw 256-bit internal roots (`bgsRootF`, `xmssRootF`) and the 129-bit salt (`saltNode`, `saltCtr`).
- Radix-5 Merkle form (`loNode`) for WOTS digests, giving at least `layerCount l * (8 * q5 * 2^64)`
  accepting 256-bit oracle outputs for every target `t < 2 ^ htP l`.
- `r2a_completeness`: `R2aOutputRefines → R2aQueriesBounded → Images.submission.Completeness`.

The eager-oracle, domain-split, and geometric-search helpers are exposed so `R2a.Budgets` can
prove the compression moment bounds without duplicating the table-splitting machinery.
-/

namespace ShrincsGolfCandidate.R2a.Completeness

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.R2a
open BgsCode Digits Requests Spec R2aRates
open ShrincsGolfCandidate.V3
open scoped ENNReal BigOperators

set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false
set_option backward.isDefEq.respectTransparency false

/-- Output refinement interface for the frozen-v3 R2a programs against `R2a.Spec` + `R2aSigRound.wireCodec`.
Definitionally equal to `R2a.Security.R2aOutputRefines` under `R2aSigRound.wireCodec`. -/
def R2aOutputRefines : Prop :=
  (∀ h sk, (evalWithAnswerFn h (Images.submission.run .keygen sk)).output = some (Spec.v3KeygenF h sk)) ∧
  (∀ h sk msg, (evalWithAnswerFn h (Images.submission.run .sign (sk, msg))).output =
    (Spec.v3SignStructF h sk msg).map Spec.encodeSig) ∧
  (∀ h msg pk sig, (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).output =
    if Spec.verifyWireF h msg pk sig then some () else none)

/-- All oracle queries of all three R2a programs have at most 7 blocks (`q.1 < 7`). -/
def R2aQueriesBounded : Prop :=
  ∀ (p : Program) (input : Input Images.submission.sizes p),
    Spec.AllQueriesBounded (Images.submission.run p input)

/-! ### Eager random-oracle table (7-block bounded queries) -/

abbrev BoundedQuery := (n : Fin 7) × Bytes (64 * (n.val + 1))
abbrev FinHash := BoundedQuery → BitVec 256

@[instance_reducible] noncomputable def tableSampler : SampleableType FinHash := by
  classical
  exact inferInstance

noncomputable def drawTable : ProbComp FinHash := @uniformSample _ tableSampler

def bounded (q : Query) (hq : q.1 < 7) : BoundedQuery :=
  ⟨⟨q.1, hq⟩, q.2⟩

def extend (c : QueryCache HashSpec) (f : FinHash) : Hash :=
  fun q => (c q).getD (if hq : q.1 < 7 then f (bounded q hq) else 0)

theorem bounded_ne {q r : Query} (hne : q ≠ r) (hq : q.1 < 7) (hr : r.1 < 7) :
    bounded q hq ≠ bounded r hr := by
  intro he
  exact hne (congrArg (fun b : BoundedQuery => (⟨b.1.val, b.2⟩ : Query)) he)

theorem extend_update (c : QueryCache HashSpec) (f : FinHash) (q : Query)
    (hq : q.1 < 7) (hc : c q = none) (v : BitVec 256) :
    extend (c.cacheQuery q v) f = extend c (Function.update f (bounded q hq) v) := by
  classical
  funext r
  by_cases e : q = r
  · subst r
    simp [extend, QueryCache.cacheQuery, hc, hq]
  · by_cases hr : r.1 < 7
    · simp [extend, QueryCache.cacheQuery, hr, Function.update_of_ne (Ne.symm e),
        Function.update_of_ne (bounded_ne (Ne.symm e) hr hq)]
    · simp [extend, QueryCache.cacheQuery, hr, Function.update_of_ne (Ne.symm e)]

theorem resample {D : Type} [Fintype D] [DecidableEq D]
    [SampleableType (D → BitVec 256)] {α : Type} (q : D) (k : (D → BitVec 256) → ProbComp α) :
    𝒮[do let v ← $ᵗ BitVec 256; let f ← $ᵗ (D → BitVec 256); k (Function.update f q v)] =
      𝒮[($ᵗ (D → BitVec 256)) >>= k] := by
  have h := evalSPMF_uniformSample_bind_update (R := BitVec 256) q
  have he := congrArg (fun m => m >>= fun t => 𝒮[k t]) h
  simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using he

attribute [local irreducible] tableSampler drawTable extend

theorem drawTable_no_failure : Pr[⊥ | drawTable] = 0 := by
  unfold drawTable
  exact @probFailure_uniformSample FinHash tableSampler

theorem eager {α : Type} (program : OracleComp HashSpec α)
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
    have hq : q.1 < 7 := all.1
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

theorem honest_bounded (hbnd : R2aQueriesBounded) (sk : SecretKey) (msg : Message) :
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

theorem every_message_bounded (hbnd : R2aQueriesBounded) (sk : SecretKey) :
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

theorem all_messages_success (sk : SecretKey) (h : Hash)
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

theorem honest_success (href : R2aOutputRefines) (h : Hash)
    (sk : SecretKey) (msg : Message) (s : Sig) (hs : v3SignStructF h sk msg = some s) :
    (evalWithAnswerFn h (Images.submission.honest sk msg)).success = true := by
  simp only [Submission.honest, evalWithAnswerFn_bind, href.1 h sk, href.2.1 h sk msg,
    hs, Option.map_some, evalWithAnswerFn_pure]
  rw [href.2.2]
  have hwf := R2aSigRound.honest_wellFormed hs
  have hcan : Spec.canonical (Spec.encodeSig s) = true := R2aSigRound.canonicalB_encodeSig s hwf
  have hdec : Spec.decodeSig (Spec.encodeSig s) = s := R2aSigRound.decodeSig_encodeSig s hwf
  have hver : Spec.verifyWireF h msg (v3KeygenF h sk) (Spec.encodeSig s) = true := by
    rw [Spec.verifyWireF, hcan, hdec, v3_correct_det h sk msg s hs]
    rfl
  rw [hver]
  rfl

/-! ### Measure / expectation and independent table splitting -/

theorem expectation_bind {α β : Type} (p : ProbComp α) (k : α → ProbComp β)
    (value : β → ENNReal) :
    expectedValue (p >>= k) value = expectedValue p (fun a => expectedValue (k a) value) := by
  simp only [expectedValue_def, probOutput_bind_eq_tsum, ← ENNReal.tsum_mul_right,
    ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

theorem expectation_pure {α : Type} (x : α) (value : α → ENNReal) :
    expectedValue (pure x : ProbComp α) value = value x := by
  let _ : DecidableEq α := Classical.decEq α
  simp [expectedValue_def, probOutput_pure, ite_mul]

theorem event_eq_of_law {α : Type} {p q : ProbComp α} (e : 𝒮[p] = 𝒮[q])
    (event : α → Prop) : Pr[event | p] = Pr[event | q] := by
  simp only [probEvent_def, e]

theorem expectation_eq_of_law {α : Type} {p q : ProbComp α}
    (e : 𝒮[p] = 𝒮[q]) (value : α → ENNReal) :
    expectedValue p value = expectedValue q value := by
  simp only [expectedValue_def, probOutput_def, e]

theorem card_bits (n : Nat) : Fintype.card (BitVec n) = 2 ^ n := by
  let e : BitVec n ≃ Fin (2 ^ n) := ⟨BitVec.toFin, BitVec.ofFin, by intro x; rfl, by intro x; rfl⟩
  rw [Fintype.card_congr e, Fintype.card_fin]

theorem cast_div_pow (a b k : Nat) :
    ((a : ENNReal) / (b : ENNReal)) ^ k = (↑(a ^ k) : ENNReal) / ↑(b ^ k) := by
  simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow, Nat.cast_pow]

theorem fraction_le (a b c d : Nat) (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a * d ≤ c * b) : (a : ENNReal) / b ≤ (c : ENNReal) / d := by
  have hb' : (b : ENNReal) ≠ 0 := by exact_mod_cast hb
  have hd' : (d : ENNReal) ≠ 0 := by exact_mod_cast hd
  rw [ENNReal.div_le_iff hb' (by simp), ← ENNReal.mul_div_right_comm,
    ENNReal.le_div_iff_mul_le (.inl hd') (.inl (by simp))]
  exact_mod_cast h

theorem uniform_pair {A B : Type} [SampleableType A] [SampleableType B]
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

theorem uniform_pair_equiv {A B C : Type} [Finite A] [Finite B]
    [SampleableType A] [SampleableType B] [SampleableType (A × B)] [SampleableType C]
    (e : A × B ≃ C) :
    𝒮[(do let a ← $ᵗ A; let b ← $ᵗ B; pure (e (a, b)))] = 𝒮[$ᵗ C] := by
  have h := congrArg (fun m => e <$> m) (uniform_pair (A := A) (B := B))
  rw [← evalSPMF_map, ← evalSPMF_map] at h
  exact (by simpa only [map_bind, map_pure] using h :
    𝒮[(do let a ← $ᵗ A; let b ← $ᵗ B; pure (e (a, b)))] =
      𝒮[e <$> ($ᵗ (A × B))]).trans
    (evalSPMF_map_bijective_uniform_cross _ e e.bijective)

def asQuery (q : BoundedQuery) : Query := ⟨q.1.val, q.2⟩

noncomputable def merge (p : Query → Prop) (f g : FinHash) : FinHash :=
  fun q => if @decide (p (asQuery q)) (Classical.propDecidable _) then f q else g q

theorem merge_law (p : Query → Prop) :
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

theorem expectation_merge (p : Query → Prop) (v : FinHash → ENNReal) :
    expectedValue drawTable v =
      expectedValue drawTable (fun f => expectedValue drawTable (fun g => v (merge p f g))) := by
  rw [← expectation_eq_of_law (merge_law p) v, expectation_bind]
  congr 1
  funext f
  simp only [expectation_bind, expectation_pure]

theorem event_merge (p : Query → Prop) (event : FinHash → Prop) (ε : ENNReal)
    (bound : ∀ f, Pr[fun g => event (merge p f g) | drawTable] ≤ ε) :
    Pr[event | drawTable] ≤ ε := by
  rw [← event_eq_of_law (merge_law p) event]
  apply probEvent_bind_le_of_forall_le
  intro f _
  change Pr[event | drawTable >>= pure ∘ merge p f] ≤ ε
  rw [← map_eq_bind_pure_comp, probEvent_map]
  exact bound f

theorem answer_merge (p : Query → Prop) (f g : FinHash) (q : Query) :
    extend ∅ (merge p f g) q =
      if @decide (p q) (Classical.propDecidable _) then extend ∅ f q else extend ∅ g q := by
  by_cases hq : q.1 < 7
  · simp [extend, hq, merge, asQuery, bounded]
  · simp [extend, hq]

/-! ### Domain separation between tree construction and grinding searches -/

def nonGrind (q : Query) : Prop :=
  tagOf q ≠ 3 ∧ ¬ (tagOf q = 0 ∧ kindOf q = 9)

def hmsgDomain (q : Query) : Prop := tagOf q = 3

def wotsDomain (l : Fin 4) (q : Query) : Prop :=
  tagOf q = 0 ∧ kindOf q = 9 ∧ (word0Of q).toNat / 256 % 16 = l.val

theorem hmsgDomain_req (ctr : Nat) (r : Node) (msg : Message) :
    hmsgDomain (reqHMsg ctr r msg) := tagOf_reqHMsg ctr r msg

theorem wotsHeader_toNat (l lf ctr : Nat) :
    (w0WotsDigest l lf ctr).toNat =
      36 + 2 ^ 8 * (l % 16) + 2 ^ 12 * (lf % 4096) + 2 ^ 24 * (ctr % 2 ^ 24) := by
  rw [w0WotsDigest, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h : 36 + 2 ^ 8 * (l % 16) + 2 ^ 12 * (lf % 4096) + 2 ^ 24 * (ctr % 2 ^ 24) < 2 ^ 48 := by
    omega
  exact h.trans_le (by decide)

theorem wotsDomain_req (l : Fin 4) (lf ctr : Nat) (ta : BitVec 64) (cur : BitVec 256) :
    wotsDomain l (reqWotsDigest l.val lf ctr ta cur) := by
  refine ⟨tagOf_reqWotsDigest .., kindOf_reqWotsDigest .., ?_⟩
  simp only [reqWotsDigest, word0Of_qBlock1, wotsHeader_toNat]
  have hl := l.isLt
  omega

/-- The positions of one digest search ask pairwise distinct requests: position `i` is xored into
the salt. -/
theorem hmsg_pos_injective (r : Node) (f : Nat) (msg : Message) :
    Function.Injective (fun i : Fin (BGS_GM + 1) => reqHMsg f (foldSalt r i.val) msg) := by
  intro i j he
  have hs : foldSalt r i.val = foldSalt r j.val := (SecCodec.hMsg_input_injective he).2.1
  have h1 : r.1 ^^^ BitVec.ofNat 64 i.val = r.1 ^^^ BitVec.ofNat 64 j.val := congrArg Prod.fst hs
  have h2 : BitVec.ofNat 64 i.val = BitVec.ofNat 64 j.val := by
    have step := congrArg (fun z => r.1 ^^^ z) h1
    simpa only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] using step
  have hi : i.val < 2 ^ 64 := lt_of_lt_of_le i.isLt (by decide)
  have hj : j.val < 2 ^ 64 := lt_of_lt_of_le j.isLt (by decide)
  have h3 := congrArg BitVec.toNat h2
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h3
  exact Fin.ext h3

theorem wots_ctr_injective (l : Fin 4) (lf : Nat) (ta : BitVec 64) (cur : BitVec 256) :
    Function.Injective (fun i : Fin (htGm l + 1) => reqWotsDigest l.val lf i.val ta cur) := by
  intro i j he
  have hcap : htGm l + 1 ≤ 2 ^ 24 := by fin_cases l <;> decide
  have hi : i.val < 2 ^ 24 := i.isLt.trans_le hcap
  have hj : j.val < 2 ^ 24 := j.isLt.trans_le hcap
  have h := congrArg (fun q => (word0Of q).toNat) he
  simp only [reqWotsDigest, word0Of_qBlock1, wotsHeader_toNat,
    Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
  exact Fin.ext (by omega)

theorem wots_not_hmsg {l : Fin 4} {q : Query} (h : wotsDomain l q) : ¬hmsgDomain q := by
  unfold hmsgDomain
  rw [h.1]
  decide

theorem wots_disjoint {l m : Fin 4} {q : Query} (ne : l ≠ m)
    (h : wotsDomain l q) : ¬wotsDomain m q :=
  fun hm => ne (Fin.ext (h.2.2.symm.trans hm.2.2))

def Agrees (h g : Hash) : Prop := ∀ q, nonGrind q → h q = g q

theorem agrees_merge (f g : FinHash) : Agrees (extend ∅ (merge nonGrind f g)) (extend ∅ f) := by
  intro q hq
  simp [answer_merge, hq]

theorem rand_congr {h g : Hash} (agree : Agrees h g) (sk : SecretKey) (msg : Message) :
    saltNode (h (reqPrfMsg (skPrfOf sk) msg)) = saltNode (g (reqPrfMsg (skPrfOf sk) msg)) := by
  rw [agree _ (by simp [nonGrind, tagOf_reqPrfMsg])]

theorem saltCtr_congr {h g : Hash} (agree : Agrees h g) (sk : SecretKey) (msg : Message) :
    saltCtr (h (reqPrfMsg (skPrfOf sk) msg)) = saltCtr (g (reqPrfMsg (skPrfOf sk) msg)) := by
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
    simpa only [bgsTopNodeF] using congrArg chainToMerkle (bgsRound_congr agree sk ta 0 ow)
  | case2 lvl p he hl _ _ ihl ihr =>
    rw [bgsTopNodeF.eq_2 _ _ _ _ _ he, if_pos hl]
    dsimp (config := { zetaDelta := true }) only
    rw [ihl, ihr, agree _ (by simp [nonGrind, tagOf_reqBgsTopMerge, kindOf_reqBgsTopMerge])]
  | case3 lvl p he hl =>
    rw [bgsTopNodeF.eq_2 _ _ _ _ _ he, if_neg hl]

private theorem bgsRoot_congr (sk : Node) (ta : BitVec 64) :
    bgsRootF h sk ta = bgsRootF g sk ta := by
  unfold bgsRootF
  rw [bgsTop_congr agree, bgsTop_congr agree,
    agree _ (by simp [nonGrind, tagOf_reqBgsTopMerge, kindOf_reqBgsTopMerge])]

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

private theorem xmssRoot_congr (sk : Node) (l : Fin 4) (ta : BitVec 64) :
    xmssRootF h sk l ta = xmssRootF g sk l ta := by
  unfold xmssRootF
  rw [xmssNode_congr agree, xmssNode_congr agree,
    agree _ (by simp [nonGrind, tagOf_reqXmssNode, kindOf_reqXmssNode])]

end RootCongruence

def layerPositions (l : Fin 4) : Nat := 448 * 2 ^ (28 - layerShift l)

def layerIndex (l : Fin 4) (t : Fin HT_TOTAL_TREES) : Fin (layerPositions l) :=
  ⟨t.val / 2 ^ layerShift l, by
    apply Nat.div_lt_of_lt_mul
    rw [layerPositions, Nat.mul_left_comm, ← pow_add,
      show layerShift l + (28 - layerShift l) = 28 by fin_cases l <;> decide]
    exact t.isLt⟩

def layerLeaf (l : Fin 4) (t : Nat) : Nat := t % 2 ^ htH l
def layerAddr (l : Fin 4) (t : Nat) : BitVec 64 := BitVec.ofNat 64 (t / 2 ^ htH l)

def childRoot (h : Hash) (sk : Node) (l : Fin 4) (t : Nat) : BitVec 256 :=
  match l with
  | ⟨0, _⟩ => bgsRootF h sk (BitVec.ofNat 64 t)
  | ⟨1, _⟩ => xmssRootF h sk 0 (BitVec.ofNat 64 t)
  | ⟨2, _⟩ => xmssRootF h sk 1 (BitVec.ofNat 64 t)
  | ⟨3, _⟩ => xmssRootF h sk 2 (BitVec.ofNat 64 t)

theorem childRoot_congr {h g : Hash} (agree : Agrees h g) (sk : Node) (l : Fin 4) (t : Nat) :
    childRoot h sk l t = childRoot g sk l t := by
  fin_cases l
  · exact bgsRoot_congr agree sk _
  all_goals exact xmssRoot_congr agree sk _ _

theorem layer_leaf_eq (l : Fin 4) (t : Fin HT_TOTAL_TREES) :
    htLeafIdx t.val l = layerLeaf l (layerIndex l t).val := rfl

theorem layer_addr_eq (l : Fin 4) (t : Fin HT_TOTAL_TREES) :
    htTreeAddr t.val l = layerAddr l (layerIndex l t).val := by
  simp only [htTreeAddr, layerAddr, layerIndex, Nat.div_div_eq_div_mul, pow_add]

attribute [local irreducible] bgsRootF xmssRootF

/-! ### Abstract geometric grinding searches and radix-5 WOTS acceptance lower bound -/

def trialCount : Option (Fin 4) → Nat
  | none => BGS_GM + 1
  | some l => htGm l + 1

def Target : Option (Fin 4) → Type
  | none => Unit
  | some l => Fin (2 ^ htP l)

def accepts : (k : Option (Fin 4)) → Target k → BitVec 256 → Bool
  | none, _ => hmsgAccept
  | some l, t => fun a => let d := loNode a; wotsAcceptC l d.1 d.2 t.val

def grindDomain : Option (Fin 4) → Query → Prop
  | none => hmsgDomain
  | some l => wotsDomain l

theorem grindDomain_not_nonGrind {k : Option (Fin 4)} {q : Query}
    (h : grindDomain k q) : ¬nonGrind q := by
  cases k with
  | none => exact fun hn => hn.1 h
  | some l => exact fun hn => hn.2 ⟨h.1, h.2.1⟩

structure Search (k : Option (Fin 4)) where
  target : Target k
  query : Nat → Query
  bounded : ∀ i, (query i).1 < 7
  injective : Function.Injective (fun i : Fin (trialCount k) => query i.val)
  domain : ∀ i, grindDomain k (query i)

def ftsSearch (r : Node) (f : Nat) (msg : Message) : Search none where
  target := ()
  query i := reqHMsg f (foldSalt r i) msg
  bounded _ := by change 0 < 7; decide
  injective := hmsg_pos_injective r f msg
  domain i := hmsgDomain_req f (foldSalt r i) msg

def wotsSearch (l : Fin 4) (lf : Nat) (ta : BitVec 64) (cur : BitVec 256) (t : Fin (2 ^ htP l)) :
    Search (some l) where
  target := t
  query i := reqWotsDigest l.val lf i ta cur
  bounded _ := by change 0 < 7; decide
  injective := wots_ctr_injective l lf ta cur
  domain i := wotsDomain_req l lf i ta cur

def ftsFor (h : Hash) (sk : SecretKey) (msg : Message) : Search none :=
  ftsSearch (saltNode (h (reqPrfMsg (skPrfOf sk) msg))) (saltCtr (h (reqPrfMsg (skPrfOf sk) msg))) msg

def wotsFor (h : Hash) (sk : SecretKey) (l : Fin 4) (t : Fin (layerPositions l)) :
    Search (some l) :=
  wotsSearch l (layerLeaf l t.val) (layerAddr l t.val) (childRoot h (skSeedOf sk) l t.val)
    ⟨htTargetF h (skSeedOf sk) l (layerAddr l t.val) (layerLeaf l t.val), Nat.mod_lt _ (htP_pos l)⟩

def Search.pred {k : Option (Fin 4)} (s : Search k) (h : Hash) (i : Nat) : Bool :=
  accepts k s.target (h (s.query i))

def Search.ctr {k : Option (Fin 4)} (s : Search k) (h : Hash) : Option Nat :=
  findCtrAux (s.pred h) (trialCount k) 0

def Search.steps {k : Option (Fin 4)} (s : Search k) (h : Hash) : Nat :=
  findCtrSteps (s.pred h) (trialCount k) 0

def Search.coord {k : Option (Fin 4)} (s : Search k) (i : Fin (trialCount k)) : BoundedQuery :=
  Completeness.bounded (s.query i.val) (s.bounded i.val)

theorem Search.coord_injective {k : Option (Fin 4)} (s : Search k) :
    Function.Injective s.coord :=
  fun _ _ he => s.injective (congrArg asQuery he)

theorem Search.answer_eq {k : Option (Fin 4)} (s : Search k) (f : FinHash)
    (i : Fin (trialCount k)) : extend ∅ f (s.query i.val) = f (s.coord i) := by
  simp [extend, s.bounded, Search.coord]

theorem Search.pred_congr {k : Option (Fin 4)} (s : Search k) {h g : Hash}
    (he : ∀ q, grindDomain k q → h q = g q) : s.pred h = s.pred g := by
  funext i
  simp only [Search.pred, he _ (s.domain i)]

theorem Search.pred_merge_nonGrind {k : Option (Fin 4)} (s : Search k) (f g : FinHash) :
    s.pred (extend ∅ (merge nonGrind f g)) = s.pred (extend ∅ g) := by
  apply s.pred_congr
  intro q hq
  simp [answer_merge, grindDomain_not_nonGrind hq]

theorem ftsFor_merge (f g : FinHash) (sk : SecretKey) (msg : Message) :
    ftsFor (extend ∅ (merge nonGrind f g)) sk msg = ftsFor (extend ∅ f) sk msg := by
  unfold ftsFor
  rw [rand_congr (agrees_merge _ _) sk msg, saltCtr_congr (agrees_merge _ _) sk msg]

theorem carry_target_congr {h g : Hash} (agree : Agrees h g) (sk : Node) (l : Fin 4)
    (ta : BitVec 64) (lf : Nat) : htTargetF h sk l ta lf = htTargetF g sk l ta lf := by
  apply congrArg (carryTarget l)
  unfold xmssAuthF
  dsimp only
  split
  · exact xmssNode_congr agree sk l ta _ _
  · rfl

theorem wotsFor_merge (f g : FinHash) (sk : SecretKey) (l : Fin 4)
    (t : Fin (layerPositions l)) :
    wotsFor (extend ∅ (merge nonGrind f g)) sk l t = wotsFor (extend ∅ f) sk l t := by
  unfold wotsFor
  rw [childRoot_congr (agrees_merge _ _) (skSeedOf sk) l t.val]
  apply congrArg (wotsSearch l (layerLeaf l t.val) (layerAddr l t.val) _)
  apply Fin.ext
  exact carry_target_congr (agrees_merge _ _) (skSeedOf sk) l _ _

theorem Search.uniform_trials {k : Option (Fin 4)} (s : Search k) :
    𝒮[(fun f => f ∘ s.coord) <$> drawTable] = 𝒮[$ᵗ (Fin (trialCount k) → BitVec 256)] := by
  classical
  rw [map_eq_bind_pure_comp]
  unfold drawTable
  exact @evalSPMF_uniformSample_map_comp_injective (Fin (trialCount k)) BoundedQuery (BitVec 256)
    _ _ _ _ _ _ tableSampler _ s.coord_injective

theorem findCtr_none (p : Nat → Bool) (n start : Nat) :
    findCtrAux p n start = none ↔ ∀ i : Fin n, p (start + i.val) = false := by
  induction n generalizing start with
  | zero => simp [findCtrAux]
  | succ n ih =>
    rw [findCtrAux, Fin.forall_fin_succ]
    cases h : p start <;>
      simp [h, ih, Fin.val_succ, Nat.add_right_comm, Nat.add_assoc]

theorem Search.ctr_none {k : Option (Fin 4)} (s : Search k) (f : FinHash) :
    s.ctr (extend ∅ f) = none ↔ ∀ i, accepts k s.target (f (s.coord i)) ≠ true := by
  rw [Search.ctr, findCtr_none]
  simp only [Nat.zero_add]
  simp only [Search.pred, s.answer_eq, Bool.not_eq_true]

/-- Lower bounds on acceptance probabilities in units of `10^-9`. -/
def minAccept : Option (Fin 4) → Nat
  | none => 17499
  | some l => ![18428, 19001, 18428, 30143] l

def failExponent : Option (Fin 4) → Nat
  | none => 423
  | some l => ![222, 229, 222, 182] l

def acceptCountLow : Option (Fin 4) → Nat
  | none => HMSG_ACCEPT_COUNT
  | some l => layerCount l * (8 * q5 * 2 ^ 64)

private theorem extract_append_words (w0 w1 w2 w3 : BitVec 64) :
    let x : BitVec 256 := (w3 ++ w2) ++ (w1 ++ w0)
    x.extractLsb' 0 64 = w0 ∧ x.extractLsb' 64 64 = w1 ∧
    x.extractLsb' 128 64 = w2 ∧ x.extractLsb' 192 64 = w3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
    rw [BitVec.getLsbD_append, if_pos (by omega : i < 128), BitVec.getLsbD_append, if_pos hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append, if_pos (by omega : 64 + i < 128),
      BitVec.getLsbD_append, if_neg (by omega : ¬ (64 + i < 64)), Nat.add_sub_cancel_left]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append, if_neg (by omega : ¬ (128 + i < 128)), Nat.add_sub_cancel_left,
      BitVec.getLsbD_append, if_pos hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append, if_neg (by omega : ¬ (192 + i < 128)),
      show 192 + i - 128 = 64 + i by omega,
      BitVec.getLsbD_append, if_neg (by omega : ¬ (64 + i < 64)), Nat.add_sub_cancel_left]

private def loNodePreimage (lo hi : BitVec 64) (top3 : Fin 8) (q : Fin q5) (w3 : BitVec 64) : BitVec 256 :=
  let w1 := BitVec.ofNat 64 (hi.toNat % 2 ^ 61 + top3.val * 2 ^ 61)
  let w2 := BitVec.ofNat 64 (5 * q.val + hi.toNat / 2 ^ 61)
  (w3 ++ w2) ++ (w1 ++ lo)

private theorem loNode_loNodePreimage (lo hi : BitVec 64) (top3 : Fin 8) (q : Fin q5) (w3 : BitVec 64)
    (hhi5 : hi.toNat < 5 * 2 ^ 61) :
    loNode (loNodePreimage lo hi top3 q w3) = (lo, hi) := by
  have hq5 := q5_spec
  have hd5 : hi.toNat / 2 ^ 61 < 5 := by omega
  have hrem : hi.toNat % 2 ^ 61 < 2 ^ 61 := Nat.mod_lt _ (by decide)
  have hw1_lt : hi.toNat % 2 ^ 61 + top3.val * 2 ^ 61 < 2 ^ 64 := by
    have := top3.isLt; omega
  have hw2_lt : 5 * q.val + hi.toNat / 2 ^ 61 < 2 ^ 64 := by
    have := q.isLt; omega
  obtain ⟨e0, e1, e2, _⟩ := extract_append_words lo
    (BitVec.ofNat 64 (hi.toNat % 2 ^ 61 + top3.val * 2 ^ 61))
    (BitVec.ofNat 64 (5 * q.val + hi.toNat / 2 ^ 61)) w3
  have h61 : ((loNodePreimage lo hi top3 q w3).extractLsb' 64 61).toNat = hi.toNat % 2 ^ 61 := by
    have hsub : ((loNodePreimage lo hi top3 q w3).extractLsb' 64 64).toNat % 2 ^ 61 =
        ((loNodePreimage lo hi top3 q w3).extractLsb' 64 61).toNat := by
      simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide))
    rw [← hsub, loNodePreimage, e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw1_lt,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]
  have hdig : digit5 (loNodePreimage lo hi top3 q w3) = hi.toNat / 2 ^ 61 := by
    unfold digit5 loNodePreimage
    rw [e2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw2_lt]
    omega
  refine Prod.ext (by unfold loNodePreimage; exact e0) ?_
  apply BitVec.eq_of_toNat_eq
  simp only [loNode, h61, hdig, BitVec.toNat_ofNat, Nat.mod_add_div, Nat.mod_eq_of_lt hi.isLt]

private theorem loNodePreimage_inj
    {lo₁ hi₁ lo₂ hi₂ : BitVec 64} {top3₁ top3₂ : Fin 8} {q₁ q₂ : Fin q5} {w3₁ w3₂ : BitVec 64}
    (hx : hi₁.toNat < 5 * 2 ^ 61) (hy : hi₂.toNat < 5 * 2 ^ 61)
    (heq : loNodePreimage lo₁ hi₁ top3₁ q₁ w3₁ = loNodePreimage lo₂ hi₂ top3₂ q₂ w3₂) :
    lo₁ = lo₂ ∧ hi₁ = hi₂ ∧ top3₁ = top3₂ ∧ q₁ = q₂ ∧ w3₁ = w3₂ := by
  have hp1 : (lo₁, hi₁) = (lo₂, hi₂) := by
    have := congrArg loNode heq
    rwa [loNode_loNodePreimage _ _ _ _ _ hx, loNode_loNodePreimage _ _ _ _ _ hy] at this
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp1
  have hq5 := q5_spec
  have hd5 : hi₁.toNat / 2 ^ 61 < 5 := by omega
  have hrem : hi₁.toNat % 2 ^ 61 < 2 ^ 61 := Nat.mod_lt _ (by decide)
  have hw3 : w3₁ = w3₂ := by
    have := congrArg (fun a : BitVec 256 => a.extractLsb' 192 64) heq
    unfold loNodePreimage at this
    rw [(extract_append_words ..).2.2.2, (extract_append_words ..).2.2.2] at this
    exact this
  have hw1 : BitVec.ofNat 64 (hi₁.toNat % 2 ^ 61 + top3₁.val * 2 ^ 61) =
      BitVec.ofNat 64 (hi₁.toNat % 2 ^ 61 + top3₂.val * 2 ^ 61) := by
    have := congrArg (fun a : BitVec 256 => a.extractLsb' 64 64) heq
    unfold loNodePreimage at this
    rw [(extract_append_words ..).2.1, (extract_append_words ..).2.1] at this
    exact this
  have hw2 : BitVec.ofNat 64 (5 * q₁.val + hi₁.toNat / 2 ^ 61) =
      BitVec.ofNat 64 (5 * q₂.val + hi₁.toNat / 2 ^ 61) := by
    have := congrArg (fun a : BitVec 256 => a.extractLsb' 128 64) heq
    unfold loNodePreimage at this
    rw [(extract_append_words ..).2.2.1, (extract_append_words ..).2.2.1] at this
    exact this
  clear heq
  have htop : top3₁ = top3₂ := by
    apply Fin.ext
    have h1 := congrArg BitVec.toNat hw1
    have hlt8 : ∀ k : Fin 8, hi₁.toNat % 2 ^ 61 + k.val * 2 ^ 61 < 2 ^ 64 := fun k => by
      have hk : k.val + 1 ≤ 8 := k.isLt
      calc hi₁.toNat % 2 ^ 61 + k.val * 2 ^ 61
          < 2 ^ 61 + k.val * 2 ^ 61 := Nat.add_lt_add_right hrem _
        _ = (k.val + 1) * 2 ^ 61 := by ring
        _ ≤ 8 * 2 ^ 61 := Nat.mul_le_mul_right _ hk
        _ = 2 ^ 64 := by decide
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt8 top3₁), Nat.mod_eq_of_lt (hlt8 top3₂)] at h1
    have hmul : top3₁.val * 2 ^ 61 = top3₂.val * 2 ^ 61 := Nat.add_left_cancel h1
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2 ^ 61) hmul
  have hqeq : q₁ = q₂ := by
    apply Fin.ext
    have h2 := congrArg BitVec.toNat hw2
    have hltq : ∀ k : Fin q5, 5 * k.val + hi₁.toNat / 2 ^ 61 < 2 ^ 64 := fun k => by
      have hk : k.val + 1 ≤ q5 := k.isLt
      calc 5 * k.val + hi₁.toNat / 2 ^ 61
          < 5 * k.val + 5 := Nat.add_lt_add_left hd5 _
        _ = 5 * (k.val + 1) := by ring
        _ ≤ 5 * q5 := Nat.mul_le_mul_left _ hk
        _ < 2 ^ 64 := by rw [hq5]; exact Nat.lt_succ_self _
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hltq q₁), Nat.mod_eq_of_lt (hltq q₂)] at h2
    have hmul : 5 * q₁.val = 5 * q₂.val := Nat.add_right_cancel h2
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) hmul
  exact ⟨rfl, rfl, htop, hqeq, hw3⟩

/-- Every accepted WOTS digest pair `(lo, hi)` (necessarily `hi < 5 * 2^61`) has at least
`8 * q5 * 2^64` preimages under `loNode : BitVec 256 → BitVec 64 × BitVec 64`. -/
theorem card_wotsAcceptC_loNode (l : Fin 4) (t : Nat) (ht : t < 2 ^ htP l) :
    layerCount l * (8 * q5 * 2 ^ 64) ≤
      (Finset.univ.filter (fun a : BitVec 256 =>
        wotsAcceptC l (loNode a).1 (loNode a).2 t = true)).card := by
  classical
  let S := { p : BitVec 64 × BitVec 64 // wotsAcceptC l p.1 p.2 t = true }
  let T := { a : BitVec 256 // wotsAcceptC l (loNode a).1 (loNode a).2 t = true }
  have hvalid (p : S) : p.1.2.toNat < 5 * 2 ^ 61 := by
    have hacc := p.2
    simp only [wotsAcceptC, Bool.and_eq_true] at hacc
    exact validC_hi_lt l p.1.1 p.1.2 hacc.1
  let f : S × Fin 8 × Fin q5 × BitVec 64 → T := fun ⟨p, top3, q, w3⟩ =>
    ⟨loNodePreimage p.1.1 p.1.2 top3 q w3, by
      rw [loNode_loNodePreimage _ _ _ _ _ (hvalid p)]
      exact p.2⟩
  have hinj : Function.Injective f := by
    rintro ⟨⟨⟨lo₁, hi₁⟩, hp₁⟩, top3₁, q₁, w3₁⟩ ⟨⟨⟨lo₂, hi₂⟩, hp₂⟩, top3₂, q₂, w3₂⟩ heq
    have hval := congrArg Subtype.val heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
      loNodePreimage_inj (hvalid ⟨(lo₁, hi₁), hp₁⟩) (hvalid ⟨(lo₂, hi₂), hp₂⟩) hval
    rfl
  have hle := Fintype.card_le_of_injective f hinj
  simp only [S, T, Fintype.card_prod, Fintype.card_fin, card_bits, Fintype.card_subtype,
    card_wotsAcceptC_pairs l t ht] at hle
  simpa only [mul_assoc] using hle

theorem card_accepts_ge (k : Option (Fin 4)) (t : Target k) :
    acceptCountLow k ≤ (Finset.univ.filter (fun a => accepts k t a = true)).card := by
  cases k with
  | none => exact le_of_eq card_hmsgAccept.symm
  | some l => exact card_wotsAcceptC_loNode l t.val t.isLt

noncomputable def badRate (k : Option (Fin 4)) : ℝ :=
  (↑(10 ^ 9 - minAccept k : Nat) : ℝ) / 10 ^ 9

theorem badRate_nonneg (k : Option (Fin 4)) : 0 ≤ badRate k := by
  unfold badRate
  positivity

theorem card_filter_not_le {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p]
    {total good : Nat} (htotal : Fintype.card α = total) (hgood : good ≤ (Finset.univ.filter p).card) :
    (Finset.univ.filter (fun a => ¬p a)).card ≤ total - good := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α)) p
  rw [Finset.card_univ, htotal] at h
  omega

theorem badProbability_le (k : Option (Fin 4)) (t : Target k) :
    Pr[fun a => accepts k t a ≠ true | ($ᵗ BitVec 256)] ≤ ENNReal.ofReal (badRate k) := by
  have hc := card_filter_not_le (fun a => accepts k t a = true) (card_bits 256) (card_accepts_ge k t)
  rw [probEvent_uniformSample, card_bits, badRate, ENNReal.ofReal_div_of_pos (by positivity)]
  simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 10),
    ENNReal.ofReal_ofNat]
  have hle1 : ((Finset.univ.filter (fun a : BitVec 256 => accepts k t a ≠ true)).card : ENNReal) /
      ((2 ^ 256 : Nat) : ENNReal) ≤ ((2 ^ 256 - acceptCountLow k : Nat) : ENNReal) / (2 ^ 256 : Nat) := by
    exact ENNReal.div_le_div_right (by exact_mod_cast hc) _
  have h : (2 ^ 256 - acceptCountLow k) * 10 ^ 9 ≤ (10 ^ 9 - minAccept k) * 2 ^ 256 := by
    cases k with
    | none => decide
    | some l => fin_cases l <;> decide
  have hle2 := fraction_le (2 ^ 256 - acceptCountLow k) (2 ^ 256) (10 ^ 9 - minAccept k) (10 ^ 9)
    (by decide) (by decide) h
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hle1.trans hle2

theorem uniform_all_bad (k : Option (Fin 4)) (t : Target k) (n : Nat) :
    Pr[fun f : Fin n → BitVec 256 => ∀ i, accepts k t (f i) ≠ true | ($ᵗ (Fin n → BitVec 256))] =
      Pr[fun a => accepts k t a ≠ true | ($ᵗ BitVec 256)] ^ n := by
  classical
  let e : {f : Fin n → BitVec 256 // ∀ i, accepts k t (f i) ≠ true} ≃
      (Fin n → {a : BitVec 256 // accepts k t a ≠ true}) :=
    ⟨fun f i => ⟨f.val i, f.property i⟩, fun g => ⟨fun i => (g i).val, fun i => (g i).property⟩,
      by intro _; rfl, by intro _; rfl⟩
  simp only [probEvent_uniformSample, ← Fintype.card_subtype]
  rw [Fintype.card_congr e, Fintype.card_pi_const, Fintype.card_pi_const, cast_div_pow]

theorem bad_tail_real (k : Option (Fin 4)) :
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

theorem search_tail {k : Option (Fin 4)} (s : Search k) :
    Pr[fun f => s.ctr (extend ∅ f) = none | drawTable] ≤ 1 / (2 : ENNReal) ^ failExponent k := by
  simp_rw [s.ctr_none]
  change Pr[(fun g : Fin (trialCount k) → BitVec 256 => ∀ i, accepts k s.target (g i) ≠ true) ∘
    (fun f => f ∘ s.coord) | drawTable] ≤ _
  rw [← probEvent_map, event_eq_of_law s.uniform_trials, uniform_all_bad]
  apply (pow_le_pow_left' (badProbability_le k s.target) _).trans
  simpa only [ENNReal.ofReal_pow (badRate_nonneg k), ENNReal.ofReal_div_of_pos (by positivity :
    (0 : ℝ) < 2 ^ failExponent k), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (bad_tail_real k)

/-! ### Signing failure union bound and Completeness -/

def signingFailure (h : Hash) (sk : SecretKey) : Prop :=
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

theorem any_signing_failure (sk : SecretKey) :
    Pr[fun f => signingFailure (extend ∅ f) sk | drawTable] ≤ FAILURE := by
  refine (event_merge nonGrind _ _ (conditional_failure sk)).trans ?_
  simpa only [pow_zero, one_mul, FAILURE] using dyadic_union 0 160 128 (by decide)

private theorem findWotsCtr_eq (h : Hash) (sk : SecretKey) (t : Fin HT_TOTAL_TREES) (l : Fin 4) :
    findWotsCtrF h l (htLeafIdx t.val l) (htTreeAddr t.val l)
        (childRoot h (skSeedOf sk) l (layerIndex l t).val)
        (htTargetF h (skSeedOf sk) l (htTreeAddr t.val l) (htLeafIdx t.val l)) =
      (wotsFor h sk l (layerIndex l t)).ctr h := by
  rw [layer_leaf_eq, layer_addr_eq]
  rfl

private theorem sign_layer_succeeds (h : Hash) (sk : SecretKey) (t : Fin HT_TOTAL_TREES) (l : Fin 4)
    (ok : (wotsFor h sk l (layerIndex l t)).ctr h ≠ none) :
    ∃ sig, v3SignHtLayerF h (skSeedOf sk) t.val l
        (childRoot h (skSeedOf sk) l (layerIndex l t).val) =
      some (sig, xmssRootF h (skSeedOf sk) l (htTreeAddr t.val l)) := by
  unfold v3SignHtLayerF
  dsimp only [Bind.bind, Option.bind, Pure.pure]
  cases hc : findWotsCtrF h l (htLeafIdx t.val l) (htTreeAddr t.val l)
      (childRoot h (skSeedOf sk) l (layerIndex l t).val)
      (htTargetF h (skSeedOf sk) l (htTreeAddr t.val l) (htLeafIdx t.val l)) with
  | none => exact (ok ((findWotsCtr_eq h sk t l).symm.trans hc)).elim
  | some ctr =>
    dsimp only [htTargetF] at hc
    rw [hc]
    exact ⟨_, rfl⟩

theorem sign_succeeds (h : Hash) (sk : SecretKey) (msg : Message)
    (ok : ¬signingFailure h sk) : ∃ s, v3SignStructF h sk msg = some s := by
  let r := saltNode (h (reqPrfMsg (skPrfOf sk) msg))
  let f := saltCtr (h (reqPrfMsg (skPrfOf sk) msg))
  have hfts : findFtsCtrF h r f msg ≠ none := fun hn => ok (Or.inl ⟨msg, hn⟩)
  cases hc : findFtsCtrF h r f msg with
  | none => exact (hfts hc).elim
  | some ctr =>
    let t := (decodeHMsg (h (reqHMsg f (foldSalt r ctr) msg))).treeIdx
    have good (l : Fin 4) : (wotsFor h sk l (layerIndex l t)).ctr h ≠ none :=
      fun hn => ok (Or.inr ⟨l, layerIndex l t, hn⟩)
    obtain ⟨s0, h0⟩ := sign_layer_succeeds h sk t ⟨0, by decide⟩ (good _)
    obtain ⟨s1, h1⟩ := sign_layer_succeeds h sk t ⟨1, by decide⟩ (good _)
    obtain ⟨s2, h2⟩ := sign_layer_succeeds h sk t ⟨2, by decide⟩ (good _)
    obtain ⟨s3, h3⟩ := sign_layer_succeeds h sk t ⟨3, by decide⟩ (good _)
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
    rw [show findFtsCtrF h (saltNode (h (reqPrfMsg (skPrfOf sk) msg)))
      (saltCtr (h (reqPrfMsg (skPrfOf sk) msg))) msg = some ctr from hc]
    simp only
    dsimp only [t, r, f] at h0' h1' h2' h3'
    simp only [h0', h1', h2', h3']
    exact ⟨_, rfl⟩

/-- **R2a Completeness:** every secret key succeeds on all `2^256` messages with probability `≥ 1 - 2^-128`. -/
theorem r2a_completeness (href : R2aOutputRefines) (hbnd : R2aQueriesBounded) :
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

end ShrincsGolfCandidate.R2a.Completeness
