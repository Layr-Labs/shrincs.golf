import ShrincsGolf
import ShrincsGolfCandidate.F5_2871.CarryFacts
import ShrincsGolfCandidate.F5_2871.Rates
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# F5_2871 Completeness infrastructure (`S = 2,843 B`)

The eager random-oracle table, the domain split, the abstract grinding searches and their tail bounds; split
out of `Completeness.lean` so that `JointCompleteness.lean` (the S 2843 joint law and union bound) can sit
between them and the completeness theorem.
-/

namespace ShrincsGolfCandidate.F5_2871.Completeness

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.F5_2871
open Requests Digits OccOwner BgsCode Spec Rates
open scoped ENNReal BigOperators

set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false
set_option backward.isDefEq.respectTransparency false

/-! ### Eager random-oracle table (6-block bounded queries) -/

abbrev BoundedQuery := (n : Fin 6) × Bytes (64 * (n.val + 1))
abbrev FinHash := BoundedQuery → BitVec 256

@[instance_reducible] noncomputable def tableSampler : SampleableType FinHash := by
  classical
  exact inferInstance

noncomputable def drawTable : ProbComp FinHash := @uniformSample _ tableSampler

def bounded (q : Query) (hq : q.1 < 6) : BoundedQuery :=
  ⟨⟨q.1, hq⟩, q.2⟩

def extend (c : QueryCache HashSpec) (f : FinHash) : Hash :=
  fun q => (c q).getD (if hq : q.1 < 6 then f (bounded q hq) else 0)

theorem bounded_ne {q r : Query} (hne : q ≠ r) (hq : q.1 < 6) (hr : r.1 < 6) :
    bounded q hq ≠ bounded r hr := by
  intro he
  exact hne (congrArg (fun b : BoundedQuery => (⟨b.1.val, b.2⟩ : Query)) he)

theorem extend_update (c : QueryCache HashSpec) (f : FinHash) (q : Query)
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

theorem honest_bounded {layout : Layout} {image : Program → Riscv.Image}
    (hbnd : F5QueriesBounded layout image) (sk : SecretKey) (msg : Message) :
    AllQueriesBounded ((f5Sub layout image).honest sk msg) := by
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

theorem every_message_bounded {layout : Layout} {image : Program → Riscv.Image}
    (hbnd : F5QueriesBounded layout image) (sk : SecretKey) :
    AllQueriesBounded ((f5Sub layout image).everyMessageSucceeds sk) := by
  have loop (messages : List Message) (ok : Bool) :
      AllQueriesBounded (forIn messages ok fun msg yes => do
        let result ← (f5Sub layout image).honest sk msg
        pure (ForInStep.yield (yes && result.success))) := by
    induction messages generalizing ok with
    | nil => exact allQueriesBounded_pure _
    | cons msg messages ih =>
      rw [List.forIn_cons]
      simp only [bind_assoc, pure_bind]
      exact allQueriesBounded_bind (honest_bounded hbnd sk msg) (fun _ => ih _)
  simpa only [Submission.everyMessageSucceeds, bind_pure] using loop Finset.univ.toList true

theorem all_messages_success {layout : Layout} {image : Program → Riscv.Image}
    (sk : SecretKey) (h : Hash)
    (honest : ∀ msg, (evalWithAnswerFn h ((f5Sub layout image).honest sk msg)).success = true) :
    evalWithAnswerFn h ((f5Sub layout image).everyMessageSucceeds sk) = true := by
  have loop (messages : List Message) :
      evalWithAnswerFn h (forIn messages true fun msg ok => do
        let result ← (f5Sub layout image).honest sk msg
        pure (ForInStep.yield (ok && result.success))) = true := by
    induction messages with
    | nil => simp only [List.forIn_nil, evalWithAnswerFn_pure]
    | cons msg messages ih =>
      rw [List.forIn_cons]
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, honest, Bool.and_true]
      exact ih
  simpa only [Submission.everyMessageSucceeds, bind_pure] using loop Finset.univ.toList

theorem honest_success {layout : Layout} {image : Program → Riscv.Image}
    (href : F5OutputRefines layout image) (h : Hash)
    (sk : SecretKey) (msg : Message) (s : Sig) (hs : signStructF h sk msg = some s) :
    (evalWithAnswerFn h ((f5Sub layout image).honest sk msg)).success = true := by
  simp only [Submission.honest, evalWithAnswerFn_bind, href.1 h sk, href.2.1 h sk msg,
    hs, Option.map_some, evalWithAnswerFn_pure]
  rw [href.2.2]
  have hver : verifyWireF h (keygenF h sk) msg (WireCodec.encodeSig s) = true := by
    apply verifyWireF_signWireF h sk msg (WireCodec.encodeSig s)
    unfold signWireF; rw [hs]; rfl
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
  by_cases hq : q.1 < 6
  · simp [extend, hq, merge, asQuery, bounded]
  · simp [extend, hq]

/-! ### Domain separation between tree construction and grinding searches -/

def nonGrind (q : Query) : Prop :=
  tagOf q ≠ 3 ∧ ¬ (tagOf q = 0 ∧ kindOf q = 9)

def hmsgDomain (q : Query) : Prop := tagOf q = 3

def wotsDomain (l : Fin 4) (q : Query) : Prop :=
  tagOf q = 0 ∧ kindOf q = 9 ∧ (word0Of q).toNat / 256 % 16 = l.val

theorem hmsgDomain_req (s : Salt) (msg : Message) :
    hmsgDomain (reqHMsgFolded s msg) := tagOf_reqHMsgFolded s msg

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

/-- The positions of one folded-salt search ask pairwise distinct requests. -/
theorem hmsg_pos_injective (s : Salt) (msg : Message) :
    Function.Injective (fun i : Fin (FTS_MAX_CTR + 1) => reqHMsgFolded (foldSalt s i.val) msg) := by
  intro i j he
  have hs : foldSalt s i.val = foldSalt s j.val := reqHMsgFolded_salt_injective he
  have hi : i.val < 2 ^ 64 := lt_of_lt_of_le i.isLt (by decide)
  have hj : j.val < 2 ^ 64 := lt_of_lt_of_le j.isLt (by decide)
  exact Fin.ext (foldSalt_injective_step s hi hj hs)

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

theorem salt_congr {h g : Hash} (agree : Agrees h g) (sk : SecretKey) (msg : Message) :
    saltOf (h (reqPrfMsg (skPrfOf sk) msg)) = saltOf (g (reqPrfMsg (skPrfOf sk) msg)) := by
  rw [agree _ (by simp [nonGrind, tagOf_reqPrfMsg])]

section RootCongruence

variable {h g : Hash} (agree : Agrees h g)
include agree

private theorem bgsGuard_congr (ri ow lf : Nat) (ta : BitVec 64) (start : Nat) (n : NodeC) (steps : Nat) :
    bgsGuardChainF h ri ow lf ta start n steps = bgsGuardChainF g ri ow lf ta start n steps := by
  induction steps generalizing n start with
  | zero => rfl
  | succ k ih =>
    simp only [bgsGuardChainF]
    rw [agree (reqBgsGuard ri ow lf start ta n) (by simp [nonGrind, tagOf_reqBgsGuard, kindOf_reqBgsGuard])]
    exact ih _ _

private theorem bgsEdge_congr (ri ow d idx : Nat) (ta : BitVec 64) (start : Nat) (n : NodeC) (steps : Nat) :
    bgsEdgeChainF h ri ow d idx ta start n steps = bgsEdgeChainF g ri ow d idx ta start n steps := by
  induction steps generalizing n start with
  | zero => rfl
  | succ k ih =>
    simp only [bgsEdgeChainF]
    rw [agree (reqBgsEdge ri ow d idx start ta n) (by simp [nonGrind, tagOf_reqBgsEdge, kindOf_reqBgsEdge])]
    exact ih _ _

private theorem bgsSubtree_congr (sk : Node) (ta : BitVec 64) (ri ow : Nat)
    (nr ns : Nat → NodeC) (roots : ∀ lf, nr lf = ns lf) (k p : Nat) :
    bgsSubtreeF h sk ta ri ow nr k p = bgsSubtreeF g sk ta ri ow ns k p := by
  induction k generalizing p with
  | zero =>
    simp only [bgsSubtreeF]
    rw [roots p]
    have hg : (if rowHasGuard ri then
        bgsGuardChainF h ri ow p ta 0 (loNodeC (h (reqPrfBgs ri ow p ta sk))) (rowCap ri (rowDepth ri))
      else zeroNodeC) = (if rowHasGuard ri then
        bgsGuardChainF g ri ow p ta 0 (loNodeC (g (reqPrfBgs ri ow p ta sk))) (rowCap ri (rowDepth ri))
      else zeroNodeC) := by
      split_ifs
      · rw [agree (reqPrfBgs ri ow p ta sk) (by simp [nonGrind, tagOf_reqPrfBgs]), bgsGuard_congr agree]
      · rfl
    rw [hg, agree _ (by simp [nonGrind, tagOf_reqBgsLeaf, kindOf_reqBgsLeaf])]
  | succ k ih =>
    simp only [bgsSubtreeF]
    rw [ih (2 * p), ih (2 * p + 1), bgsEdge_congr agree, bgsEdge_congr agree,
      agree _ (by simp [nonGrind, tagOf_reqBgsMerge, kindOf_reqBgsMerge])]

private theorem bgsRoundRootC_congr (sk : Node) (ta : BitVec 64) (k ow : Nat) :
    bgsRoundRootC h sk ta k ow = bgsRoundRootC g sk ta k ow := by
  induction k generalizing ow with
  | zero => exact bgsSubtree_congr agree sk ta 11 ow _ _ (fun _ => rfl) 3 0
  | succ k ih =>
    exact bgsSubtree_congr agree sk ta (11 - (k + 1)) ow _ _ (fun lf => ih _) 4 0

private theorem bgsTopLeafC_congr (sk : Node) (ta : BitVec 64) (u : Nat) :
    bgsTopLeafC h sk ta u = bgsTopLeafC g sk ta u := by
  exact bgsSubtree_congr agree sk ta 0 u _ _ (fun lf => bgsRoundRootC_congr agree sk ta 10 _) 4 0

private theorem bgsTopNodeM_congr (sk : Node) (ta : BitVec 64) (k p : Nat) :
    bgsTopNodeM h sk ta k p = bgsTopNodeM g sk ta k p := by
  induction k generalizing p with
  | zero =>
    simp only [bgsTopNodeM]
    rw [bgsTopLeafC_congr agree, bgsTopLeafC_congr agree,
      agree _ (by simp [nonGrind, tagOf_reqBgsTopMerge5, kindOf_reqBgsTopMerge5])]
  | succ k ih =>
    simp only [bgsTopNodeM]
    rw [ih (2 * p), ih (2 * p + 1),
      agree _ (by simp [nonGrind, tagOf_reqBgsTopMerge, kindOf_reqBgsTopMerge])]

private theorem bgsRoot256_congr (sk : Node) (ta : BitVec 64) :
    bgsRoot256F h sk ta = bgsRoot256F g sk ta := by
  unfold bgsRoot256F
  rw [bgsTopNodeM_congr agree, bgsTopNodeM_congr agree,
    agree _ (by simp [nonGrind, tagOf_reqBgsTopMerge, kindOf_reqBgsTopMerge])]

private theorem wotsChain_congr (l : Fin 4) (lf ch : Nat) (ta : BitVec 64)
    (start : Nat) (n : NodeC) (steps : Nat) :
    wotsChainF h l lf ch ta start n steps = wotsChainF g l lf ch ta start n steps := by
  induction steps generalizing n start with
  | zero => rfl
  | succ k ih =>
    simp only [wotsChainF]
    rw [agree (reqWotsStep l.val lf ch start ta n) (by simp [nonGrind, tagOf_reqWotsStep, kindOf_reqWotsStep])]
    exact ih _ _

private theorem xmssNodeM_congr (sk : Node) (l : Fin 4) (ta : BitVec 64) (height idx : Nat) :
    xmssNodeMF h sk l ta height idx = xmssNodeMF g sk l ta height idx := by
  induction height generalizing idx with
  | zero =>
    have he : (fun c : Fin (htL l) =>
        wotsChainF h l idx c.val ta 0 (loNodeC (h (reqPrfWots l.val idx c.val ta sk))) (htW l - 1)) =
        (fun c =>
        wotsChainF g l idx c.val ta 0 (loNodeC (g (reqPrfWots l.val idx c.val ta sk))) (htW l - 1)) := by
      funext c
      rw [agree (reqPrfWots l.val idx c.val ta sk) (by simp [nonGrind, tagOf_reqPrfWots]),
        wotsChain_congr agree]
    simp only [xmssNodeMF, wotsLeafF]
    rw [he, agree _ (by simp [nonGrind, tagOf_reqWotsCompress, kindOf_reqWotsCompress])]
  | succ n ih =>
    simp only [xmssNodeMF]
    rw [ih (2 * idx), ih (2 * idx + 1),
      agree _ (by simp [nonGrind, tagOf_reqXmssNode, kindOf_reqXmssNode])]

private theorem xmssRoot256_congr (sk : Node) (l : Fin 4) (ta : BitVec 64) :
    xmssRoot256F h sk l ta = xmssRoot256F g sk l ta := by
  unfold xmssRoot256F
  dsimp only
  rw [xmssNodeM_congr agree, xmssNodeM_congr agree,
    agree _ (by simp [nonGrind, tagOf_reqXmssNode, kindOf_reqXmssNode])]

end RootCongruence

def layerPositions (l : Fin 4) : Nat := 2 ^ (37 - htShift l)

def layerIndex (l : Fin 4) (t : Position) : Fin (layerPositions l) :=
  ⟨t.val / 2 ^ htShift l, by
    apply Nat.div_lt_of_lt_mul
    rw [layerPositions, ← pow_add, show htShift l + (37 - htShift l) = 37 by fin_cases l <;> decide]
    exact t.isLt⟩

def layerLeaf (l : Fin 4) (t : Nat) : Nat := t % 2 ^ htH l
def layerAddr (l : Fin 4) (t : Nat) : BitVec 64 := BitVec.ofNat 64 (t / 2 ^ htH l)

def childRoot (h : Hash) (sk : Node) (l : Fin 4) (t : Nat) : BitVec 256 :=
  match l with
  | ⟨0, _⟩ => bgsRoot256F h sk (BitVec.ofNat 64 t)
  | ⟨1, _⟩ => xmssRoot256F h sk ⟨0, by decide⟩ (BitVec.ofNat 64 t)
  | ⟨2, _⟩ => xmssRoot256F h sk ⟨1, by decide⟩ (BitVec.ofNat 64 t)
  | ⟨3, _⟩ => xmssRoot256F h sk ⟨2, by decide⟩ (BitVec.ofNat 64 t)

theorem childRoot_congr {h g : Hash} (agree : Agrees h g) (sk : Node) (l : Fin 4) (t : Nat) :
    childRoot h sk l t = childRoot g sk l t := by
  fin_cases l
  · exact bgsRoot256_congr agree sk _
  all_goals exact xmssRoot256_congr agree sk _ _

theorem layer_leaf_eq (l : Fin 4) (t : Position) :
    htLeafIdx t.val l = layerLeaf l (layerIndex l t).val := rfl

theorem layer_addr_eq (l : Fin 4) (t : Position) :
    htTreeAddr t.val l = layerAddr l (layerIndex l t).val := by
  simp only [htTreeAddr, layerAddr, layerIndex, Nat.div_div_eq_div_mul, pow_add]

theorem htTarget_layer_eq (h : Hash) (sk : Node) (l : Fin 4) (t : Position) :
    htTargetF h sk t.val l =
      carryTarget l (xmssNodeMF h sk l (layerAddr l (layerIndex l t).val) 0 (layerLeaf l (layerIndex l t).val ^^^ 1)) := by
  unfold htTargetF xmssAuthF
  rw [layer_leaf_eq l t, layer_addr_eq l t]
  simp [authZero]

attribute [local irreducible] bgsRoot256F xmssRoot256F

/-! ### Abstract geometric grinding searches and Fermat-5 acceptance lower bounds -/

def trialCount : Option (Fin 4) → Nat
  | none => FTS_MAX_CTR + 1
  | some l => htGm l + 1

def Target : Option (Fin 4) → Type
  | none => Nat → Nat
  | some l => Fin (htT l)

def accepts : (k : Option (Fin 4)) → Target k → BitVec 256 → Bool
  | none, tgt => hmsgAcceptT tgt
  | some l, t => fun a => wotsAcceptAns l a t.val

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
  bounded : ∀ i, (query i).1 < 6
  injective : Function.Injective (fun i : Fin (trialCount k) => query i.val)
  domain : ∀ i, grindDomain k (query i)

def ftsSearch (tgt : Nat → Nat) (s : Salt) (msg : Message) : Search none where
  target := tgt
  query i := reqHMsgFolded (foldSalt s i) msg
  bounded _ := by change 0 < 6; decide
  injective := hmsg_pos_injective s msg
  domain i := hmsgDomain_req (foldSalt s i) msg

def wotsSearch (l : Fin 4) (lf : Nat) (ta : BitVec 64) (cur : BitVec 256) (t : Fin (htT l)) :
    Search (some l) where
  target := t
  query i := reqWotsDigest l.val lf i ta cur
  bounded _ := by change 0 < 6; decide
  injective := wots_ctr_injective l lf ta cur
  domain i := wotsDomain_req l lf i ta cur

def ftsFor (h : Hash) (sk : SecretKey) (msg : Message) : Search none :=
  ftsSearch (gcTgtF h (skSeedOf sk)) (saltOf (h (reqPrfMsg (skPrfOf sk) msg))) msg

def wotsFor (h : Hash) (sk : SecretKey) (l : Fin 4) (t : Fin (layerPositions l)) :
    Search (some l) :=
  wotsSearch l (layerLeaf l t.val) (layerAddr l t.val) (childRoot h (skSeedOf sk) l t.val)
    ⟨carryTarget l (xmssNodeMF h (skSeedOf sk) l (layerAddr l t.val) 0 (layerLeaf l t.val ^^^ 1)),
     carryTarget_lt l _⟩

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
  rw [salt_congr (agrees_merge _ _) sk msg]
  have htgt : gcTgtF (extend ∅ (merge nonGrind f g)) (skSeedOf sk) = gcTgtF (extend ∅ f) (skSeedOf sk) := by
    funext pos
    unfold gcTgtF
    rw [xmssNodeM_congr (agrees_merge _ _)]
  rw [htgt]

theorem wotsFor_merge (f g : FinHash) (sk : SecretKey) (l : Fin 4)
    (t : Fin (layerPositions l)) :
    wotsFor (extend ∅ (merge nonGrind f g)) sk l t = wotsFor (extend ∅ f) sk l t := by
  unfold wotsFor
  rw [childRoot_congr (agrees_merge _ _) (skSeedOf sk) l t.val]
  apply congrArg (wotsSearch l (layerLeaf l t.val) (layerAddr l t.val) _)
  apply Fin.ext
  exact congrArg (carryTarget l) (xmssNodeM_congr (agrees_merge _ _) (skSeedOf sk) l _ _ _)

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

/-- Conservative lower bounds on acceptance probabilities in units of `10^-9`. -/
def minAccept : Option (Fin 4) → Nat
  | none => 9006
  | some l => ![18996, 20424, 18956, 23135] l

/-- Conservative failure exponents `log2(1 / (1 - p)^trials)`. -/
def failExponent : Option (Fin 4) → Nat
  | none => 435
  | some l => ![229, 247, 229, 139] l

def acceptCountLow : Option (Fin 4) → Nat
  | none => HMSG_ACCEPT_COUNT
  | some l => layerCount l * (64 * QUINT_PAIR_NZ)

noncomputable def badRate (k : Option (Fin 4)) : ℝ := ((10 ^ 9 - minAccept k : Nat) : ℝ) / 10 ^ 9

theorem badRate_nonneg (k : Option (Fin 4)) : 0 ≤ badRate k := by
  unfold badRate; positivity

theorem card_accepts_ge (k : Option (Fin 4)) (t : Target k) :
    acceptCountLow k ≤ (Finset.univ.filter (fun a : BitVec 256 => accepts k t a = true)).card := by
  cases k with
  | none =>
    simp only [acceptCountLow, accepts]
    exact le_of_eq ((card_hmsgAcceptT_eq t).trans card_hmsgAccept).symm
  | some l =>
    simp only [acceptCountLow, accepts]
    exact card_wotsAcceptAns_ge l t.val t.isLt

private theorem card_filter_not_le {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p]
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
    | none => norm_num [failExponent, trialCount, FTS_MAX_CTR, badRate, minAccept]
    | some l =>
      fin_cases l <;> norm_num [failExponent, trialCount, htGm, htCtrCap, badRate, minAccept]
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

end ShrincsGolfCandidate.F5_2871.Completeness
