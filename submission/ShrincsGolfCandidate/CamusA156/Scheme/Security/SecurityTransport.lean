-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.Upstream.EagerCache
import ShrincsGolfCandidate.CamusA156.Scheme.Security.OfferFresh
import ShrincsGolfCandidate.CamusA156.Scheme.Security.StoppedPrefix
import ShrincsGolfCandidate.CamusA156.Scheme.Security.OraclePlan
import ShrincsGolfCandidate.CamusA156.Scheme.Security.MatcherFrozenJoint
import VCVio.EvalDist.Expectation
import Std
import ShrincsGolfCandidate.CamusA156.Scheme.Security.EarlyFalling
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000
set_option maxRecDepth 32768
section
noncomputable section
namespace A156.Eager
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open A156.Support A156.Frequency A156.Supply
open scoped ENNReal Classical
local notation "W" => A156.Window.World
theorem table_in (D : Finset Query) (f : D→ BitVec 256) (q : Query) (hq : q ∈ D) :
  extend D ∅ f q=f ⟨q,hq⟩:=by simp [extend,hq]
theorem table_out (D : Finset Query) (f : D→ BitVec 256) (q : Query) (hq : q ∉ D) :
  extend D ∅ f q=0:=by
 simp [extend,hq]
 rfl
theorem table_injective (D : Finset Query) :
  Function.Injective (fun f : D→ BitVec 256=>(extend D ∅ f : W)):=by
 intro g h eq
 funext q
 have same : extend D ∅ g q.val=extend D ∅ h q.val:=congrFun eq q.val
 simpa only [table_in D _ _ q.property] using same
theorem table_perm (D : Finset Query) :
   ((Finset.univ : Finset (D→ BitVec 256)).toList.map
     (fun f=>(extend D ∅ f : W))).Perm (allTables (fun _=>0) D.toList):=by
 apply (List.perm_ext_iff_of_nodup
   ((Finset.nodup_toList _).map (table_injective D)) (allTables_nodup _ _)).mpr
 intro h
 rw [List.mem_map,complete]
 constructor
 · rintro ⟨f,_,rfl⟩ q hq
   exact table_out D f q (fun h=>hq (Finset.mem_toList.mpr h))
 · intro outside
   refine ⟨fun x=>h x.val,Finset.mem_toList.mpr (Finset.mem_univ _),?_⟩
   funext q
   by_cases hq : q ∈ D
   · exact table_in D _ q hq
   · exact (table_out D _ q hq).trans (outside q (fun e=>hq (Finset.mem_toList.mp e))).symm
theorem mass_univ {α : Type} [Fintype α] (P : α → Prop) :
    mass (Finset.univ : Finset α).toList P=(Finset.univ.filter P).card:=by
  let _ : DecidableEq α := Classical.decEq α
  unfold mass
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((Finset.nodup_toList _).filter _),List.toFinset_filter]
  simp
theorem table_event (D : Finset Query) (P : W→ Prop) :
  Pr[fun g=>P (extend D ∅ g) | tableDraw D] =
   (mass (allTables (fun _=>0) D.toList) P : ℝ≥0∞) /
   ((allTables (fun _=>0) D.toList).length : ℝ≥0∞):=by
 have same:=table_perm D
 have num:=same.countP_eq (fun h=>decide (P h))
 rw [List.countP_map] at num
 change mass (Finset.univ : Finset (D→ BitVec 256)).toList (fun f=>P (extend D ∅ f)) =
  mass (allTables (fun _=>0) D.toList) P at num
 rw [mass_univ] at num
 have den:=same.length_eq
 rw [List.length_map,Finset.length_toList,Finset.card_univ] at den
 rw [← num,← den]
 exact @probEvent_uniformSample _ (tableSampler D) _ _ _
end A156.Eager
end
end
section
noncomputable section
namespace A156.Eager
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open A156.Support A156.Frequency A156.Supply
open scoped ENNReal Classical
local notation "W" => A156.Window.World
def supported (S : List Query) (P : W→ Prop) :=
 ∀ g h,AgreeOn S g h→ (P h ↔ P g)
theorem pivot (xs : List W) (z : W) (S : List Query) (P : W→ Prop)
  (bal : ∀ q ∈ S,Balanced xs q) (dep : supported S P) :
  (allTables z S).length * mass xs P ≤ xs.length * mass (allTables z S) P:=by
 rw [Nat.mul_comm xs.length]
 apply TopSep.mass_le_of_balanced bal
 intro g _
 rw [mass_rebind_eq dep g z,allTables_length_eq S g z,Nat.mul_comm]
theorem sum_mass (xs : List W) (P : W→ Prop) :
  mass xs P + mass xs (fun g => ¬ P g)=xs.length:=by
 rw [← mass_sum xs P (fun g => ¬ P g) (fun _ hp hn=>hn hp)]
 exact (mass_congr xs _ _ (fun g=>iff_true_intro (Classical.em (P g)))).trans
  (mass_true xs)
theorem cross (xs : List W) (z : W) (S : List Query) (P : W→ Prop)
  (bal : ∀ q ∈ S,Balanced xs q) (dep : supported S P) :
  (allTables z S).length * mass xs P=xs.length * mass (allTables z S) P:=by
 have upper:=pivot xs z S P bal dep
 have lower:=pivot xs z S (fun g => ¬ P g) bal (fun g h agr=>not_congr (dep g h agr))
 have total:=congrArg (fun k=>(allTables z S).length * k) (sum_mass xs P)
 have base:=congrArg (fun k=>xs.length * k) (sum_mass (allTables z S) P)
 rw [Nat.mul_add,Nat.mul_comm (allTables z S).length xs.length] at total
 rw [Nat.mul_add] at base
 omega
theorem balanced_fraction (xs : List W) (z : W) (S : List Query) (P : W→ Prop)
  (pos : 0 < xs.length) (bal : ∀ q ∈ S,Balanced xs q) (dep : supported S P) :
  (mass xs P : ℝ≥0∞) / (xs.length : ℝ≥0∞) =
  (mass (allTables z S) P : ℝ≥0∞) / ((allTables z S).length : ℝ≥0∞):=by
 apply (ENNReal.div_eq_div_iff
  (Nat.cast_ne_zero.mpr (not_empty z S).ne') (ENNReal.natCast_ne_top _)
  (Nat.cast_ne_zero.mpr pos.ne') (ENNReal.natCast_ne_top _)).mpr
 rw [← Nat.cast_mul,← Nat.cast_mul,cross xs z S P bal dep]
theorem event_eq {α : Type} (p : OracleComp HashSpec α) (E : α → Prop)
    (S : List Query) (z : W) (dep : supported S (fun g=>E (evalWithAnswerFn g p))) :
    Pr[E | withRandomOracle p] =
      (mass (allTables z S) (fun g=>E (evalWithAnswerFn g p)) : ℝ≥0∞) /
        ((allTables z S).length : ℝ≥0∞):=by
  classical
  let D:=footprint p ∪ S.toFinset
  rw [probEvent_eager p E D Finset.subset_union_left]
  exact (table_event D (fun g=>E (evalWithAnswerFn g p))).trans
    (balanced_fraction _ z S _ (not_empty _ _) (fun _ hq=>Support.balanced _
      (Finset.mem_toList.mpr (Finset.mem_union_right _ (List.mem_toFinset.mpr hq)))) dep)
end A156.Eager
end
end
section
noncomputable section
namespace A156.Eager
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open A156.Support A156.Frequency A156.Supply
open scoped ENNReal Classical
local notation "W" => A156.Window.World
theorem ratio_le (a b n d : Nat) (pos : 0 < b) (dpos : 0 < d)
  (bound : d*a ≤ n*b) :
  (a : ℝ≥0∞) / (b : ℝ≥0∞) ≤ (n : ℝ≥0∞) / (d : ℝ≥0∞):=by
 rw [ENNReal.div_le_iff (Nat.cast_ne_zero.mpr pos.ne') (ENNReal.natCast_ne_top _),
  ← ENNReal.mul_div_right_comm,ENNReal.le_div_iff_mul_le
   (.inl (Nat.cast_ne_zero.mpr dpos.ne')) (.inl (ENNReal.natCast_ne_top _)),
  mul_comm (a : ℝ≥0∞),← Nat.cast_mul,← Nat.cast_mul]
 exact Nat.cast_le.mpr bound
theorem limit {α : Type} (p : OracleComp HashSpec α) (E : α → Prop)
    (S : List Query) (z : W) (k : Nat)
    (dep : supported S (fun g=>E (evalWithAnswerFn g p)))
    (cap : 2^k * mass (allTables z S) (fun g=>E (evalWithAnswerFn g p)) ≤
      (allTables z S).length) :
    Pr[E | withRandomOracle p] ≤ 1/2^k:=by
  rw [event_eq p E S z dep]
  have eq:=ratio_le _ _ 1 (2^k) (not_empty z S) (Nat.two_pow_pos k)
    (cap.trans_eq (Nat.one_mul _).symm)
  simpa only [Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] using eq
theorem supported_of_restrict {α : Type} (p : OracleComp HashSpec α)
    (E : α → Prop) (S : List Query) (z : W)
    (same : ∀ h : Hash,evalWithAnswerFn (Support.restrict z S h) p=evalWithAnswerFn h p) :
    supported S (fun g=>E (evalWithAnswerFn g p)):=by
  intro g h agr
  have eq : Support.restrict z S h=Support.restrict z S g:=by
    funext q
    unfold Support.restrict
    by_cases hq : q ∈ S
    · rw [if_pos hq,if_pos hq,agr q hq]
    · rw [if_neg hq,if_neg hq]
  change E (evalWithAnswerFn h p) ↔ E (evalWithAnswerFn g p)
  rw [← same h,← same g,eq]
theorem complementary (p : OracleComp HashSpec Bool) :
  Pr[= true | withRandomOracle p] + Pr[= false | withRandomOracle p]=1:=by
 have hc:=probEvent_compl (withRandomOracle p) (fun b : Bool=>b=true)
 have hf : Pr[⊥ | withRandomOracle p]=0:=by simp
 have ne : (fun b : Bool => ¬ (b=true))=(fun b : Bool=>b=false):=by
  funext b; cases b <;> simp
 rw [hf,tsub_zero,ne,probEvent_eq_eq_probOutput,probEvent_eq_eq_probOutput] at hc
 exact hc
end A156.Eager
end
end
section
noncomputable section
namespace A156.Early.CoinsLift
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open A156.Trace A156.Flow A156.Frozen A156.Sampling
open A156.Paid (Signature link play_link)
open A156.Yukon A156.Early.KeyHiding A156.Early.StoppedPrefix A156.Early.LoggedForgery
open scoped BigOperators ENNReal Classical
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 A156.Eager.tableDraw A156.Eager.extend
def piPMF {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type} [∀ i,Fintype (α i)]
    (μ : ∀ i,PMF (α i)) : PMF (∀ i,α i) :=
  ⟨fun f => ∏ i : ι,μ i (f i),by
    have hsum : ∑ f : (∀ i,α i),∏ i : ι,μ i (f i)=1:=by
      rw [← Fintype.prod_sum (fun i x => μ i x)]
      apply Finset.prod_eq_one
      intro i _
      have h1:=(μ i).tsum_coe
      rw [tsum_fintype] at h1
      exact h1
    rw [← hsum]
    exact hasSum_fintype _⟩
theorem piPMF_apply {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type} [∀ i,Fintype (α i)]
    (μ : ∀ i,PMF (α i)) (f : ∀ i,α i) :
    piPMF μ f = ∏ i : ι,μ i (f i):=rfl
theorem piPMF_marginal {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type} [∀ i,Fintype (α i)]
    (μ : ∀ i,PMF (α i)) (i₀ : ι) (F : α i₀ → ℝ≥0∞) :
    ∑ f : (∀ i,α i),piPMF μ f * F (f i₀) = ∑ x : α i₀,μ i₀ x * F x:=by
  let g : ∀ i : ι, α i → ℝ≥0∞ := fun i x =>
    if h : i=i₀ then μ i x * F (h ▸ x) else μ i x
  have hterm : ∀ f : (∀ i,α i),piPMF μ f * F (f i₀) = ∏ i : ι,g i (f i):=by
    intro f
    rw [piPMF_apply,← Finset.mul_prod_erase Finset.univ (fun i => μ i (f i)) (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ (fun i=>g i (f i)) (Finset.mem_univ i₀)]
    have hg0 : g i₀ (f i₀) = μ i₀ (f i₀) * F (f i₀):=by simp [g]
    have hrest : ∏ i ∈ Finset.univ.erase i₀,g i (f i) =
        ∏ i ∈ Finset.univ.erase i₀,μ i (f i):=by
      apply Finset.prod_congr rfl
      intro i hi
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      simp [g,hne]
    rw [hg0,hrest]
    ac_rfl
  calc
    ∑ f : (∀ i,α i),piPMF μ f * F (f i₀)
        = ∑ f : (∀ i,α i),∏ i : ι,g i (f i):=Finset.sum_congr rfl (fun f _=>hterm f)
    _ = ∏ i : ι,∑ x : α i,g i x:=(Fintype.prod_sum g).symm
    _=(∑ x : α i₀,g i₀ x) * ∏ i ∈ Finset.univ.erase i₀,∑ x : α i,g i x :=
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)).symm
    _=(∑ x : α i₀,μ i₀ x * F x) * 1:=by
          congr 1
          · apply Finset.sum_congr rfl
            intro x _
            simp [g]
          · apply Finset.prod_eq_one
            intro i hi
            have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
            have hsum : ∑ x : α i,g i x = ∑ x : α i,μ i x :=
              Finset.sum_congr rfl (fun x _=>by simp [g,hne])
            have h1:=(μ i).tsum_coe
            rw [tsum_fintype] at h1
            exact hsum.trans h1
    _ = ∑ x : α i₀,μ i₀ x * F x:=mul_one _
def probExpect {α : Type} (p : ProbComp α) (F : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' x : α, Pr[= x | p] * F x
theorem probExpect_pure {α : Type} (a : α) (F : α → ℝ≥0∞) :
    probExpect (pure a) F=F a:=by
  let _ : DecidableEq α := Classical.decEq α
  unfold probExpect
  rw [tsum_eq_single a]
  · simp
  · intro x hx
    rw [probOutput_pure,if_neg hx,zero_mul]
theorem probExpect_bind {α β : Type} (p : ProbComp α) (k : α → ProbComp β) (F : β → ℝ≥0∞) :
    probExpect (p >>= k) F=probExpect p (fun a=>probExpect (k a) F):=by
  unfold probExpect
  simp_rw [probOutput_bind_eq_tsum,← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro a
  simp_rw [mul_assoc,ENNReal.tsum_mul_left]
theorem probExpect_map {α β : Type} (f : α → β) (p : ProbComp α) (F : β → ℝ≥0∞) :
    probExpect (f <$> p) F=probExpect p (fun a=>F (f a)):=by
  rw [map_eq_pure_bind,probExpect_bind]
  simp_rw [probExpect_pure]
theorem probEvent_eq_probExpect {α : Type} (p : ProbComp α) (E : α → Prop) :
    Pr[E | p]=probExpect p (fun x=>if E x then 1 else 0):=by
  unfold probExpect
  rw [probEvent_eq_tsum_ite]
  apply tsum_congr
  intro x
  by_cases hx : E x <;> simp [hx]
theorem probExpect_unifSpec (n : Nat) (F : Fin (n + 1)→ ℝ≥0∞) :
  probExpect (query (spec:=unifSpec) n : ProbComp (Fin (n + 1))) F =
   ∑ v : Fin (n + 1),PMF.uniformOfFintype (Fin (n + 1)) v * F v:=by
 unfold probExpect
 rw [tsum_fintype]
 apply Finset.sum_congr rfl
 intro v _
 congr 1
 simp [probOutput_query,PMF.uniformOfFintype_apply]
def shared : QueryImpl ShrincsGolf.World (StateT (QueryCache HashSpec) ProbComp) :=
 unifFwdImpl HashSpec + HashSpec.randomOracle
def fixed (h : Hash) : QueryImpl ShrincsGolf.World ProbComp
 | .inl coin=>query (spec:=unifSpec) coin
 | .inr q=>pure (h q)
def worldFootprint {α : Type} (program : OracleComp ShrincsGolf.World α) : Finset Query :=
  OracleComp.construct (fun _ => ∅) (fun q _ tails =>
    let rest:=Finset.univ.biUnion tails
    match q with
    | .inl _=>rest
    | .inr r=>insert r rest) program
@[simp] theorem worldFootprint_pure {α : Type} (a : α) :
    worldFootprint (pure a) = ∅ := rfl
theorem mem_worldFootprint_inl {α : Type} (coin : unifSpec.Domain)
    (k : ShrincsGolf.World.Range (.inl coin)→ OracleComp ShrincsGolf.World α) (r : Query) :
    r ∈ worldFootprint ((liftM (ShrincsGolf.World.query (.inl coin)) : OracleComp ShrincsGolf.World _) >>= k) ↔
      ∃ x,r ∈ worldFootprint (k x):=by
  change r ∈ Finset.univ.biUnion (fun v=>worldFootprint (k v)) ↔ _
  rw [Finset.mem_biUnion]
  exact ⟨fun ⟨a,_,ha⟩=>⟨a,ha⟩,fun ⟨x,hx⟩=>⟨x,Finset.mem_univ x,hx⟩⟩
theorem mem_worldFootprint_inr {α : Type} (q : Query)
    (k : ShrincsGolf.World.Range (.inr q)→ OracleComp ShrincsGolf.World α) (r : Query) :
    r ∈ worldFootprint ((liftM (ShrincsGolf.World.query (.inr q)) : OracleComp ShrincsGolf.World _) >>= k) ↔
      r=q ∨ ∃ x,r ∈ worldFootprint (k x):=by
  change r ∈ insert q (Finset.univ.biUnion (fun v=>worldFootprint (k v))) ↔ _
  rw [Finset.mem_insert,Finset.mem_biUnion]
  exact ⟨fun h=>h.imp id (fun ⟨a,_,ha⟩=>⟨a,ha⟩),
         fun h=>h.imp id (fun ⟨x,hx⟩=>⟨x,Finset.mem_univ x,hx⟩)⟩
attribute [local irreducible] worldFootprint
private theorem worldFootprint_tail {α : Type} (q : ShrincsGolf.World.Domain)
    (k : ShrincsGolf.World.Range q→ OracleComp ShrincsGolf.World α)
    (x : ShrincsGolf.World.Range q) :
    worldFootprint (k x) ⊆
      worldFootprint ((liftM (ShrincsGolf.World.query q) : OracleComp ShrincsGolf.World _) >>= k):=by
  intro r hr
  cases q with
  | inl coin=>exact (mem_worldFootprint_inl coin k r).mpr ⟨x,hr⟩
  | inr q=>exact (mem_worldFootprint_inr q k r).mpr (Or.inr ⟨x,hr⟩)
private theorem worldFootprint_head {α : Type} (q : Query)
    (k : ShrincsGolf.World.Range (.inr q)→ OracleComp ShrincsGolf.World α) :
    q ∈ worldFootprint ((liftM (ShrincsGolf.World.query (.inr q)) : OracleComp ShrincsGolf.World _) >>= k) :=
  (mem_worldFootprint_inr q k q).mpr (Or.inl rfl)
private theorem tsum_probOutput_tableDraw (D : Finset Query) :
  ∑' g, Pr[= g | A156.Eager.tableDraw D] = 1 := by
 rw [tsum_probOutput_eq_sub]
 have hf : Pr[⊥ | A156.Eager.tableDraw D]=0:=by
  unfold A156.Eager.tableDraw; simp
 rw [hf,tsub_zero]
theorem shared_eager {α : Type} (program : OracleComp ShrincsGolf.World α) (D : Finset Query)
    (all : worldFootprint program ⊆ D) (c : QueryCache HashSpec) :
    𝒮[(simulateQ shared program).run' c] =
      𝒮[do let g ← A156.Eager.tableDraw D; simulateQ (fixed (A156.Eager.extend D c g)) program]:=by
  induction program using OracleComp.inductionOn generalizing c with
  | pure a =>
      apply evalSPMF_ext
      intro y
      simp only [simulateQ_pure,StateT.run'_eq,StateT.run_pure,map_pure,
        probOutput_bind_eq_tsum,ENNReal.tsum_mul_right,tsum_probOutput_tableDraw,one_mul]
  | query_bind q k ih =>
      have htail (x : ShrincsGolf.World.Range q):=(worldFootprint_tail q k x).trans all
      rw [simulateQ_bind,simulateQ_spec_query,StateT.run'_eq,StateT.run_bind,map_bind]
      change 𝒮[(shared q).run c >>= fun u => (simulateQ shared (k u.1)).run' u.2] = _
      cases q with
      | inl coin =>
          change 𝒮[((do let v ← query (spec:=unifSpec) coin; pure (v,c)) : ProbComp _) >>= _]=_
          simp only [bind_assoc,pure_bind]
          trans 𝒮[do let v ← query (spec:=unifSpec) coin; let g ← A156.Eager.tableDraw D; simulateQ (fixed (A156.Eager.extend D c g)) (k v)]
          · apply evalSPMF_bind_congr' _
            intro v
            exact ih v (htail v) c
          · rw [evalSPMF_bind_bind_swap]
            apply evalSPMF_bind_congr' _
            intro g
            rw [simulateQ_bind,simulateQ_spec_query]
            rfl
      | inr q =>
          have hq : q ∈ D:=all (worldFootprint_head q k)
          change 𝒮[(HashSpec.randomOracle q).run c >>= _]=_
          rw [randomOracle.run_eq]
          simp only [simulateQ_bind,simulateQ_spec_query,fixed,pure_bind]
          cases hc : c q with
          | some v =>
              simp only [pure_bind]
              have h (g : D→ BitVec 256) : A156.Eager.extend D c g q=v:=by
                unfold A156.Eager.extend; simp [hc]
              simp_rw [h]
              exact ih v (htail v) c
          | none =>
              simp only [bind_assoc,pure_bind]
              let f : (D → BitVec 256) → ProbComp α :=
                fun g=>simulateQ (fixed (A156.Eager.extend D c g)) (k (A156.Eager.extend D c g q))
              trans 𝒮[do let v ← $ᵗ BitVec 256; let g ← A156.Eager.tableDraw D; f (Function.update g ⟨q,hq⟩ v)]
              · apply evalSPMF_bind_congr' _
                intro v
                rw [ih v (htail v) (c.cacheQuery q v)]
                apply evalSPMF_bind_congr' _
                intro g
                have hval : A156.Eager.extend D c (Function.update g ⟨q,hq⟩ v) q=v:=by
                  unfold A156.Eager.extend; simp [hc,hq]
                simp only [f,hval,A156.Eager.extend_update D c g q hq hc v]
              · unfold A156.Eager.tableDraw
                exact @A156.Eager.absorb D _ _ (A156.Eager.tableSampler D) α ⟨q,hq⟩ f
def count {α : Type} (program : OracleComp ShrincsGolf.World α) : Nat→ OracleComp ShrincsGolf.World (α × Nat) :=
  OracleComp.construct (fun value used=>pure (value,used)) (fun q _ recur used =>
    (liftM (ShrincsGolf.World.query q) : OracleComp ShrincsGolf.World (ShrincsGolf.World.Range q)) >>= fun answer =>
      recur answer (used + hashCost q)) program
@[simp] theorem count_pure {α : Type} (value : α) (used : Nat) :
    count (pure value) used=pure (value,used):=rfl
theorem count_query {α : Type} (q : ShrincsGolf.World.Domain)
    (next : ShrincsGolf.World.Range q→ OracleComp ShrincsGolf.World α) (used : Nat) :
    count ((liftM (ShrincsGolf.World.query q) : OracleComp ShrincsGolf.World (ShrincsGolf.World.Range q)) >>= next) used =
      (liftM (ShrincsGolf.World.query q) : OracleComp ShrincsGolf.World (ShrincsGolf.World.Range q)) >>= fun answer =>
        count (next answer) (used + hashCost q):=rfl
private def runWithState {ι α σ : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (charge : spec.Domain→ Nat)
    (program : OracleComp spec α) (state : σ) : ProbComp (α × Nat × σ) :=
  (fun result=>(result.1.1,Multiplicative.toAdd result.1.2,result.2)) <$>
    ((simulateQ (impl.withAddCost charge) program).run).run state
private theorem runWithState_query {ι α σ : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (charge : spec.Domain→ Nat)
    (q : spec.Domain) (next : spec.Range q→ OracleComp spec α) (state : σ) :
    runWithState impl charge
        ((liftM (OracleSpec.query q) : OracleComp spec (spec.Range q)) >>= next) state =
      ((impl q).run state >>= fun step =>
        (fun result=>(result.1,charge q + result.2.1,result.2.2)) <$>
          runWithState impl charge (next step.1) step.2):=by
  simp [runWithState,QueryImpl.withAddCost_apply,
    WriterT.run_bind,AddWriterT.run_addTell,
    WriterT.run_liftM,StateT.run_bind,StateT.run_map,
    bind_assoc,map_bind,Functor.map_map]
private theorem project_count {α : Type} (program : OracleComp ShrincsGolf.World α)
    (cache : QueryCache HashSpec) (used : Nat) :
    (simulateQ shared (count program used)).run' cache =
      (fun result : α × Nat × QueryCache HashSpec=>(result.1,used + result.2.1)) <$>
        runWithState shared hashCost program cache:=by
  induction program using OracleComp.inductionOn generalizing cache used with
  | pure value=>simp [count,runWithState]
  | query_bind q next ih =>
      rw [count_query,simulateQ_bind,simulateQ_spec_query,StateT.run'_eq,StateT.run_bind,
        map_bind,runWithState_query,map_bind]
      apply bind_congr
      intro step
      rw [Functor.map_map]
      change (simulateQ shared (count (next step.1) (used + hashCost q))).run' step.2 = _
      simpa only [Function.comp_apply,Nat.add_assoc] using ih step.1 step.2 (used + hashCost q)
theorem shared_count_eq_counted {α : Type} (program : OracleComp ShrincsGolf.World α)
    (cache : QueryCache HashSpec) :
    (simulateQ shared (count program 0)).run' cache =
      (simulateQ countedOracle program).run.run' cache := by
  rw [project_count]
  simp only [Nat.zero_add,runWithState,countedOracle,shared,StateT.run'_eq,Functor.map_map]
  rfl
theorem worldFootprint_count {α : Type} (program : OracleComp ShrincsGolf.World α) (used : Nat) :
    worldFootprint (count program used)=worldFootprint program:=by
  induction program using OracleComp.inductionOn generalizing used with
  | pure value=>simp [count_pure]
  | query_bind q next ih =>
      rw [count_query]
      ext r
      cases q with
      | inl coin =>
          rw [mem_worldFootprint_inl,mem_worldFootprint_inl]
          simp [ih]
      | inr q =>
          rw [mem_worldFootprint_inr,mem_worldFootprint_inr]
          simp [ih]
abbrev runFixed {α : Type} (h : Hash) (p : OracleComp ShrincsGolf.World α) (u : Nat) :
    ProbComp (α × Nat) :=
  simulateQ (fixed h) (count p u)
@[simp] theorem runFixed_pure {α : Type} (h : Hash) (a : α) (u : Nat) :
    runFixed h (pure a) u=pure (a,u):=rfl
theorem runFixed_query {α : Type} (h : Hash) (q : ShrincsGolf.World.Domain)
    (k : ShrincsGolf.World.Range q→ OracleComp ShrincsGolf.World α) (u : Nat) :
    runFixed h ((liftM (ShrincsGolf.World.query q) : OracleComp ShrincsGolf.World _) >>= k) u =
      fixed h q >>= fun v=>runFixed h (k v) (u + hashCost q):=by
  unfold runFixed
  rw [count_query,simulateQ_bind,simulateQ_spec_query]
theorem runFixed_bind {α β : Type} (h : Hash) (p : OracleComp ShrincsGolf.World α)
    (k : α → OracleComp ShrincsGolf.World β) (u : Nat) :
    runFixed h (p >>= k) u=runFixed h p u >>= fun r=>runFixed h (k r.1) r.2:=by
  induction p using OracleComp.inductionOn generalizing u with
  | pure a=>simp [runFixed_pure]
  | query_bind q f ih =>
      rw [bind_assoc,runFixed_query,runFixed_query,bind_assoc]
      exact bind_congr fun v=>ih v _
theorem runFixed_map {α β : Type} (h : Hash) (f : α → β)
    (p : OracleComp ShrincsGolf.World α) (u : Nat) :
    runFixed h (f <$> p) u=(fun r=>(f r.1,r.2)) <$> runFixed h p u:=by
  rw [map_eq_pure_bind,runFixed_bind,map_eq_pure_bind]
  apply bind_congr
  intro r
  rfl
theorem counted_eager {α : Type} (program : OracleComp ShrincsGolf.World α) (D : Finset Query)
    (all : worldFootprint program ⊆ D) :
    𝒮[(simulateQ countedOracle program).run.run' ∅] =
      𝒮[do let g ← A156.Eager.tableDraw D; runFixed (A156.Eager.extend D ∅ g) program 0]:=by
  rw [← shared_count_eq_counted program ∅]
  exact shared_eager (count program 0) D (by rwa [worldFootprint_count]) ∅
theorem counted_ext {α : Type} (p q : OracleComp ShrincsGolf.World α)
    (heq : ∀ h,𝒮[runFixed h p 0] = 𝒮[runFixed h q 0]) :
    𝒮[(simulateQ countedOracle p).run.run' ∅] =
      𝒮[(simulateQ countedOracle q).run.run' ∅] := by
  let D:=worldFootprint p ∪ worldFootprint q
  rw [counted_eager p D Finset.subset_union_left,counted_eager q D Finset.subset_union_right]
  exact evalSPMF_bind_congr' _ fun g => heq _
theorem counted_probEvent_eager {α : Type} (program : OracleComp ShrincsGolf.World α)
    (D : Finset Query) (all : worldFootprint program ⊆ D) (E : α × Nat→ Prop) :
    Pr[E | (simulateQ shared (count program 0)).run' ∅] =
      ∑ g : D→ BitVec 256,
        Pr[= g | A156.Eager.tableDraw D] * Pr[E | runFixed (A156.Eager.extend D ∅ g) program 0]:=by
  rw [← probEvent_evalSPMF, shared_eager (count program 0) D (by rwa [worldFootprint_count]) ∅,
      probEvent_evalSPMF,probEvent_bind_eq_tsum,tsum_fintype]
def calls {α : Type} (h : Hash) (p : OracleComp HashSpec α) : Nat :=
  OracleComp.construct (fun _=>0) (fun q _ next=>1 + next (h q)) p
theorem calls_eq_log_length {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    calls h p=(A156.Yukon.log h p).length:=by
  induction p using OracleComp.inductionOn with
  | pure a=>simp [calls,A156.Yukon.log_pure]
  | query_bind q k ih =>
      rw [A156.Yukon.log_query,List.length_cons]
      change 1 + calls h (k (h q))=(A156.Yukon.log h (k (h q))).length + 1
      rw [ih,Nat.add_comm]
theorem runFixed_liftM_hash {α : Type} (h : A156.Window.World) (p : OracleComp HashSpec α) (u : Nat) :
    runFixed h (liftM p : OracleComp ShrincsGolf.World α) u =
      pure (evalWithAnswerFn h p,u + calls h p):=by
  induction p using OracleComp.inductionOn generalizing u with
  | pure a =>
      change runFixed h (pure a) u=pure (a,u + 0)
      simp [runFixed_pure]
  | query_bind q k ih =>
      rw [liftM_bind,evalWithAnswerFn_bind]
      change runFixed h ((liftM (ShrincsGolf.World.query (.inr q)) : OracleComp ShrincsGolf.World _) >>= _) u =
        pure (_,u + (1 + calls h (k (h q))))
      rw [runFixed_query]
      change (pure (h q) >>= _)=_
      rw [pure_bind,ih]
      simp [hashCost,Nat.add_assoc]
      rfl
theorem runFixed_liftM_prob {α : Type} (h : Hash) (p : ProbComp α) (u : Nat) :
    runFixed h (liftM p : OracleComp ShrincsGolf.World α) u =
      (fun a=>(a,u)) <$> p:=by
  induction p using OracleComp.inductionOn with
  | pure a =>
      change runFixed h (pure a) u=(fun x=>(x,u)) <$> pure a
      simp [runFixed_pure]
  | query_bind coin k ih =>
      rw [liftM_bind,map_bind]
      change runFixed h ((liftM (ShrincsGolf.World.query (.inl coin)) : OracleComp ShrincsGolf.World _) >>= _) u=_
      rw [runFixed_query]
      change (query (spec:=unifSpec) coin >>= fun v=>runFixed h (liftM (k v)) (u + 0))=_
      simp only [Nat.add_zero]
      apply bind_congr
      intro v
      exact ih v
abbrev Programs (sizes : Sizes) :=
 (p : Program)→ Input sizes p→ OracleComp HashSpec (Option (ShrincsGolf.Output sizes p))
def machinePrograms (sub : Submission) : Programs sub.sizes :=
 fun p input=>(·.output) <$> sub.run p input
def refPrograms : Programs exactSizes
 | .keygen,sk=>A156.Yukon.oracle (A156.Port.reference (.keygen sk))
 | .sign,(sk,m)=>A156.Yukon.oracle (A156.Port.reference (.sign sk m))
 | .verify,(m,pk,sig)=>A156.Yukon.oracle (A156.Port.reference (.verify m pk sig))
def signingOracle {sizes : Sizes} (programs : Programs sizes) (sk : SecretKey) :
    QueryImpl (SigningSpec sizes) (WriterT (SigningLog sizes) (OracleComp ShrincsGolf.World)) :=
  QueryImpl.withLogging fun msg=>liftM (programs .sign (sk,msg))
abbrev gameHandlers {sizes : Sizes} (programs : Programs sizes) (sk : SecretKey) :=
  QueryImpl.ofLift ShrincsGolf.World (WriterT (SigningLog sizes) (OracleComp ShrincsGolf.World)) +
    signingOracle programs sk
def interact {sizes : Sizes} (programs : Programs sizes) (sk : SecretKey)
    (adv : Adversary sizes) (pk : PublicKey) :
    OracleComp ShrincsGolf.World (Option (Forgery sizes) × SigningLog sizes) :=
  (simulateQ (gameHandlers programs sk) (adv pk)).run
def checkForgery {sizes : Sizes} (programs : Programs sizes) (pk : PublicKey)
    (log : SigningLog sizes) (forgery : Forgery sizes) : OracleComp HashSpec Bool:=do
  let accepted ← programs .verify (forgery.message,pk,forgery.signature)
  return accepted.isSome && decide (¬ log.Contains forgery.message forgery.signature)
def gameAt {sizes : Sizes} (programs : Programs sizes) (sk : SecretKey)
    (adv : Adversary sizes) : OracleComp ShrincsGolf.World Bool:=do
  let some pk ← liftM (programs .keygen sk) | return false
  let (final,log) ← interact programs sk adv pk
  let some forgery:=final | return false
  let forged ← liftM (checkForgery programs pk log forgery)
  return decide log.WithinLifetime && forged
def game {sizes : Sizes} (programs : Programs sizes) (adv : Adversary sizes) :
    OracleComp ShrincsGolf.World Bool:=do
  let sk ← liftM ($ᵗ SecretKey : ProbComp SecretKey)
  gameAt programs sk adv
def experiment {sizes : Sizes} (programs : Programs sizes) (adv : Adversary sizes) :
    ProbComp (Bool × Nat) :=
  (simulateQ countedOracle (game programs adv)).run.run' ∅
set_option backward.isDefEq.respectTransparency false in
theorem machine_signingOracle (sub : Submission) (sk : SecretKey) :
  signingOracle (machinePrograms sub) sk=sub.signingOracle sk:=by
 unfold signingOracle Submission.signingOracle
 congr 1
 funext msg
 simp only [machinePrograms,map_eq_pure_bind,liftM_bind,liftM_pure]
theorem machine_interact (sub : Submission) (sk : SecretKey)
  (adv : Adversary sub.sizes) (pk : PublicKey) :
  interact (machinePrograms sub) sk adv pk=sub.interact sk adv pk:=by
 unfold interact Submission.interact gameHandlers
 rw [machine_signingOracle]
theorem machine_checkForgery (sub : Submission) (pk : PublicKey)
  (log : SigningLog sub.sizes) (forgery : Forgery sub.sizes) :
  checkForgery (machinePrograms sub) pk log forgery=sub.checkForgery pk log forgery:=by
 simp only [checkForgery,Submission.checkForgery,machinePrograms,bind_map_left]
set_option backward.isDefEq.respectTransparency false in
theorem machine_game (sub : Submission) (adv : Adversary sub.sizes) :
  game (machinePrograms sub) adv=sub.game adv:=by
 simp only [game,gameAt,Submission.game,machine_interact,machine_checkForgery,
  machinePrograms,liftM_map,bind_map_left]
 congr 1
 funext sk
 congr 1
 funext run
 cases run.output with
 | none=>rfl
 | some pk =>
   dsimp only
   congr 1
   funext result
   rcases result with ⟨final,log⟩
   cases final <;> rfl
theorem machine_experiment (sub : Submission) (adv : Adversary sub.sizes) :
  experiment (machinePrograms sub) adv=sub.securityExperiment adv:=by
 unfold experiment Submission.securityExperiment
 rw [machine_game]
theorem experiment_probEvent_eager {sizes : Sizes} (programs : Programs sizes)
    (adv : Adversary sizes) (D : Finset Query) (all : worldFootprint (game programs adv) ⊆ D)
    (E : Bool × Nat→ Prop) :
    Pr[E | experiment programs adv] =
      ∑ g : D→ BitVec 256,
        Pr[= g | A156.Eager.tableDraw D] *
          Pr[E | runFixed (A156.Eager.extend D ∅ g) (game programs adv) 0]:=by
  have hlaw : 𝒮[experiment programs adv] =
      𝒮[(simulateQ shared (count (game programs adv) 0)).run' ∅] :=
    congrArg evalSPMF (shared_count_eq_counted (game programs adv) ∅).symm
  rw [probEvent_congr' (fun _ _ => Iff.rfl) hlaw]
  exact counted_probEvent_eager (game programs adv) D all E
theorem oracle_eval_and_calls {α : Type} (h : Hash) (p : Job α) :
    evalWithAnswerFn h (A156.Yukon.oracle p)=(play h p).2 ∧
    calls h (A156.Yukon.oracle p)=(play h p).1.length:=by
  refine ⟨?_,?_⟩
  · rw [← A156.Yukon.result h (A156.Yukon.oracle p),A156.Yukon.plan_oracle]
  · rw [calls_eq_log_length,A156.Yukon.log,A156.Yukon.plan_oracle]
attribute [local irreducible] A156.Port.reference A156.Yukon.oracle
theorem refPrograms_keygen (h : A156.Window.World) (sk : SecretKey) :
  evalWithAnswerFn h (refPrograms .keygen sk)=some (play h (A156.Frozen.generate sk)).2 ∧
  calls h (refPrograms .keygen sk)=(play h (A156.Frozen.generate sk)).1.length:=by
 dsimp only [refPrograms]
 have hBoth:=oracle_eval_and_calls h (A156.Port.reference (.keygen sk))
 have hgen:=A156.Port.gen_run h sk
 exact ⟨hBoth.1.trans (congrArg Prod.snd hgen),hBoth.2.trans (congrArg (fun u=>u.1.length) hgen)⟩
theorem refPrograms_sign (h : A156.Window.World) (sk : SecretKey) (m : Message) :
  evalWithAnswerFn h (refPrograms .sign (sk,m)) =
   (play h (A156.Frozen.signFull A156.Frozen.Wire.pack sk m)).2 ∧
  calls h (refPrograms .sign (sk,m)) =
   (play h (A156.Frozen.signFull A156.Frozen.Wire.pack sk m)).1.length:=by
 dsimp only [refPrograms]
 have hBoth:=oracle_eval_and_calls h (A156.Port.reference (.sign sk m))
 have hsign:=A156.Port.sign_run h sk m
 exact ⟨hBoth.1.trans (congrArg Prod.snd hsign),hBoth.2.trans (congrArg (fun u=>u.1.length) hsign)⟩
theorem refPrograms_verify (h : A156.Window.World) (m : Message) (pk : PublicKey) (sig : Signature) :
  evalWithAnswerFn h (refPrograms .verify (m,pk,sig)) =
   A156.Port.verdict (play h (A156.Flow.verify A156.Frozen.verifier pk m sig)).2 ∧
  calls h (refPrograms .verify (m,pk,sig)) =
   (play h (A156.Flow.verify A156.Frozen.verifier pk m sig)).1.length:=by
 dsimp only [refPrograms]
 have hBoth:=oracle_eval_and_calls h (A156.Port.reference (.verify m pk sig))
 have hver:=A156.Port.verify_run h pk m sig
 exact ⟨hBoth.1.trans (congrArg Prod.snd hver),hBoth.2.trans (congrArg (fun u=>u.1.length) hver)⟩
def toPairOpt (o : Option (Forgery exactSizes)) : Option (Message × Signature) :=
 o.map fun f=>(f.message,f.signature)
def toSignLog (l : SigningLog exactSizes) : SignLog :=
 l.map fun e=>(e.1,e.2)
theorem toSignLog_length (l : SigningLog exactSizes) :
  (toSignLog l).length=l.length:=List.length_map _
theorem lifetime_eq_shrincs : A156.Paid.lifetime=ShrincsGolf.LIFETIME:=by
 unfold A156.Paid.lifetime ShrincsGolf.LIFETIME
 rfl
theorem toSignLog_withinLifetime_iff (l : SigningLog exactSizes) :
  A156.Early.LoggedForgery.WithinLifetime (toSignLog l) ↔ l.WithinLifetime:=by
 unfold A156.Early.LoggedForgery.WithinLifetime SigningLog.WithinLifetime
 rw [toSignLog_length,lifetime_eq_shrincs]
theorem toSignLog_contains_iff (l : SigningLog exactSizes) (m : Message) (sig : Signature) :
   LogContains (toSignLog l) m sig ↔ l.Contains m sig:=by
 unfold LogContains SigningLog.Contains toSignLog
 constructor
 · rintro ⟨p,hp,hm,hs⟩
   obtain ⟨e,he,rfl⟩:=List.mem_map.mp hp
   exact ⟨e,he,hm,hs⟩
 · rintro ⟨e,he,hm,hs⟩
   exact ⟨(e.1,e.2),List.mem_map.mpr ⟨e,he,rfl⟩,hm,hs⟩
structure CoinTree where
 Space : Type
 fintype : Fintype Space
 dist : PMF Space
 eval : Space→ SignAdv
def coinTree
   (oa : OracleComp (ShrincsGolf.World + SigningSpec exactSizes) (Option (Forgery exactSizes))) :
   CoinTree :=
 OracleComp.recOn oa
   (fun out =>
     { Space := PUnit
       fintype:=inferInstance
       dist:=PMF.pure ()
       eval:=fun _ => .done (toPairOpt out) })
   (fun t _ ih =>
     match t,ih with
     | .inl (.inl n),ih =>
         let _ : ∀ v : Fin (n + 1),Fintype (ih v).Space:=fun v=>(ih v).fintype
         { Space := (v : Fin (n + 1)) × (ih v).Space
           fintype:=inferInstance
           dist:=(PMF.uniformOfFintype (Fin (n + 1))).bind fun v =>
             ((ih v).dist).map fun c=>⟨v,c⟩
           eval:=fun p=>(ih p.1).eval p.2 }
     | .inl (.inr q),ih =>
         let _ : ∀ ans : BitVec 256,Fintype (ih ans).Space:=fun ans=>(ih ans).fintype
         { Space := (ans : BitVec 256) → (ih ans).Space
           fintype:=inferInstance
           dist:=piPMF (fun ans=>(ih ans).dist)
           eval:=fun f => .askHash q fun ans=>(ih ans).eval (f ans) }
     | .inr m,ih =>
         let _ : ∀ out : Option (Bytes 2740),Fintype (ih out).Space:=fun out=>(ih out).fintype
         { Space := (out : Option (Bytes 2740)) → (ih out).Space
           fintype:=inferInstance
           dist:=piPMF (fun out=>(ih out).dist)
           eval:=fun f => .askSign m fun out=>(ih out).eval (f out) })
def AdvCoins (adv : Adversary exactSizes) : Type :=
 (pk : PublicKey)→ (coinTree (adv pk)).Space
instance instFintypeAdvCoins (adv : Adversary exactSizes) : Fintype (AdvCoins adv) :=
 @Pi.instFintype PublicKey (fun pk=>(coinTree (adv pk)).Space)
  inferInstance inferInstance (fun pk=>(coinTree (adv pk)).fintype)
def advDist (adv : Adversary exactSizes) : PMF (AdvCoins adv) :=
 @piPMF PublicKey inferInstance inferInstance (fun pk=>(coinTree (adv pk)).Space)
  (fun pk=>(coinTree (adv pk)).fintype) (fun pk=>(coinTree (adv pk)).dist)
def fixAdv (adv : Adversary exactSizes) (ω : AdvCoins adv) : Key→ SignAdv :=
 fun pk=>(coinTree (adv pk)).eval (ω pk)
theorem advDist_sum_eq_one (adv : Adversary exactSizes) :
  ∑ ω : AdvCoins adv,advDist adv ω = 1:=by
 have h1:=(advDist adv).tsum_coe
 rw [tsum_fintype] at h1
 exact h1
private theorem play_done_eq {A : Type} (h : A156.Window.World) (a : A) : play h (.done a)=([],a):=by
  unfold play; rfl
private theorem play_ask_eq {A : Type} (h : A156.Window.World) (q : Query) (k : Answer→ Job A) :
    play h (.ask q k)=((q,h q) :: (play h (k (h q))).1,(play h (k (h q))).2):=by
  conv=>lhs; unfold play
private def interactJobWith (sJob : Message→ Job (Option Signature)) :
  SignAdv→ Job (Option (Message × Signature) × SignLog)
 | .done out => .done (out,[])
 | .askHash q cont => .ask q fun ans=>interactJobWith sJob (cont ans)
 | .askSign m cont =>
   link (sJob m) fun out =>
    link (interactJobWith sJob (cont out)) fun res =>
     .done (res.1,(m,out) :: res.2)
private theorem interactJobWith_eq (sk : SecretKey) (a : SignAdv) :
  interactJobWith (A156.Frozen.signFull wirePack sk) a=interactJob sk a:=by
 induction a with
 | done out=>rfl
 | askHash q cont ih =>
   unfold interactJobWith interactJob
   exact congrArg (Plan.ask q) (funext ih)
 | askSign m cont ih =>
   unfold interactJobWith interactJob
   congr 1
   funext out
   rw [ih out]
private theorem play_interactWith_askSign (sJob : Message→ Job (Option Signature))
  (h : A156.Window.World) (m : Message) (cont : Option Signature→ SignAdv) :
  let s:=play h (sJob m)
  let t:=play h (interactJobWith sJob (cont s.2))
  play h (interactJobWith sJob (.askSign m cont))=(s.1 ++ t.1,(t.2.1,(m,s.2) :: t.2.2)):=by
 intro s t
 change play h (link (sJob m) fun out =>
   link (interactJobWith sJob (cont out)) fun res => .done (res.1,(m,out) :: res.2))=_
 rw [play_link]
 dsimp only
 change (s.1 ++ (play h (link (interactJobWith sJob (cont s.2)) fun res => .done (res.1,(m,s.2) :: res.2))).1,
  (play h (link (interactJobWith sJob (cont s.2)) fun res => .done (res.1,(m,s.2) :: res.2))).2)=_
 rw [play_link]
 dsimp only
 change (s.1 ++ (t.1 ++ (play h (.done (t.2.1,(m,s.2) :: t.2.2))).1),
  (play h (.done (t.2.1,(m,s.2) :: t.2.2))).2)=_
 rw [play_done_eq,List.append_nil]
private abbrev genHandlers (sProg : Message→ OracleComp HashSpec (Option Signature)) :=
 QueryImpl.ofLift ShrincsGolf.World (WriterT (SigningLog exactSizes) (OracleComp ShrincsGolf.World)) +
  (QueryImpl.withLogging fun msg=>liftM (sProg msg) :
   QueryImpl (SigningSpec exactSizes) (WriterT (SigningLog exactSizes) (OracleComp ShrincsGolf.World)))
private theorem runFixed_interact_gen
   (h : A156.Window.World)
   (sProg : Message→ OracleComp HashSpec (Option Signature))
   (sJob : Message→ Job (Option Signature))
   (hs : ∀ m,evalWithAnswerFn h (sProg m)=(play h (sJob m)).2 ∧
              calls h (sProg m)=(play h (sJob m)).1.length)
   (a : OracleComp (ShrincsGolf.World + SigningSpec exactSizes) (Option (Forgery exactSizes)))
   (u : Nat) (F : (Option (Message × Signature) × SignLog) × Nat→ ℝ≥0∞) :
   let _ : Fintype (coinTree a).Space:=(coinTree a).fintype
   probExpect (runFixed h ((simulateQ (genHandlers sProg) a).run) u)
     (fun r=>F ((toPairOpt r.1.1,toSignLog r.1.2),r.2)) =
   ∑ c : (coinTree a).Space,
     (coinTree a).dist c *
       F ((play h (interactJobWith sJob ((coinTree a).eval c))).2,
          u + (play h (interactJobWith sJob ((coinTree a).eval c))).1.length):=by
 induction a generalizing u F with
 | pure out =>
     have hsim0 : (simulateQ (genHandlers sProg) (.pure out)).run=pure (out,[]):=by
       change (simulateQ (genHandlers sProg) (pure out)).run=pure (out,[])
       rw [simulateQ_pure,WriterT.run_pure]
       rfl
     rw [hsim0,runFixed_pure,probExpect_pure]
     change F ((toPairOpt out,toSignLog []),u) =
       ∑ c : PUnit,PMF.pure () c *
         F ((play h (interactJobWith sJob (.done (toPairOpt out)))).2,
            u + (play h (interactJobWith sJob (.done (toPairOpt out)))).1.length)
     rw [Fintype.sum_unique,PMF.pure_apply_self,one_mul]
     change F ((toPairOpt out,toSignLog []),u) =
       F ((play h (.done (toPairOpt out,[]))).2,u + (play h (.done (toPairOpt out,[]))).1.length)
     rw [play_done_eq]
     rfl
 | queryBind t k ih =>
     have hsim : (simulateQ (genHandlers sProg) (.queryBind t k)).run =
         ((genHandlers sProg t).run >>= fun step =>
           (fun res=>(res.1,step.2 ++ res.2)) <$>
             (simulateQ (genHandlers sProg) (k step.1)).run):=by
       change (simulateQ (genHandlers sProg) (liftM (OracleSpec.query t) >>= k)).run=_
       rw [simulateQ_bind,simulateQ_spec_query,WriterT.run_bind]
     rw [hsim,runFixed_bind,probExpect_bind]
     cases t with
     | inl wq =>
         cases wq with
         | inl n =>
             have hrun : runFixed h ((genHandlers sProg (.inl (.inl n))).run) u =
                 (fun v=>((v,[]),u)) <$> (query (spec:=unifSpec) n : ProbComp (Fin (n + 1))):=by
               change runFixed h ((liftM (ShrincsGolf.World.query (.inl n)) : OracleComp ShrincsGolf.World _) >>=
                 fun v=>pure (v,[])) u=_
               rw [runFixed_query]
               change (query (spec:=unifSpec) n >>= fun v=>pure ((v,[]),u + 0))=_
               simp only [Nat.add_zero,map_eq_pure_bind]
             rw [hrun,probExpect_map,probExpect_unifSpec]
             simp only [List.nil_append,runFixed_map,probExpect_map]
             let _ : ∀ v : Fin (n + 1),Fintype (coinTree (k v)).Space:=fun v=>(coinTree (k v)).fintype
             change ∑ v : Fin (n + 1),PMF.uniformOfFintype (Fin (n + 1)) v *
                 probExpect (runFixed h ((simulateQ (genHandlers sProg) (k v)).run) u)
                   (fun r=>F ((toPairOpt r.1.1,toSignLog r.1.2),r.2)) =
               ∑ p : (v : Fin (n + 1)) × (coinTree (k v)).Space,
                 ((PMF.uniformOfFintype (Fin (n + 1))).bind fun v =>
                   ((coinTree (k v)).dist).map fun c=>(⟨v,c⟩ : (v : Fin (n + 1)) × (coinTree (k v)).Space)) p *
                 F ((play h (interactJobWith sJob ((coinTree (k p.1)).eval p.2))).2,
                    u + (play h (interactJobWith sJob ((coinTree (k p.1)).eval p.2))).1.length)
             rw [Fintype.sum_sigma]
             apply Finset.sum_congr rfl
             intro v _
             rw [ih v u F,Finset.mul_sum]
             apply Finset.sum_congr rfl
             intro c _
             rw [← mul_assoc]
             congr 1
             rw [PMF.bind_apply,tsum_eq_single v]
             · congr 1
               rw [PMF.map_apply,tsum_eq_single c]
               · simp
               · intro c' hc'
                 have hne : (⟨v,c⟩ : (v : Fin (n + 1)) × (coinTree (k v)).Space) ≠ ⟨v,c'⟩:=by
                   intro heq; exact hc' (eq_of_heq (Sigma.mk.inj heq).2).symm
                 simp [hne]
             · intro v' hv'
               have hzero : ((coinTree (k v')).dist.map fun c' =>
                   (⟨v',c'⟩ : (v : Fin (n + 1)) × (coinTree (k v)).Space)) ⟨v,c⟩=0:=by
                 rw [PMF.map_apply]
                 apply ENNReal.tsum_eq_zero.mpr
                 intro c'
                 have hne : (⟨v,c⟩ : (v : Fin (n + 1)) × (coinTree (k v)).Space) ≠ ⟨v',c'⟩:=by
                   intro heq; exact hv' (Sigma.mk.inj heq).1.symm
                 simp [hne]
               simp [hzero]
         | inr q =>
             have hrun : runFixed h ((genHandlers sProg (.inl (.inr q))).run) u =
                 pure ((h q,[]),u + 1):=by
               change runFixed h ((liftM (ShrincsGolf.World.query (.inr q)) : OracleComp ShrincsGolf.World _) >>=
                 fun v=>pure (v,[])) u=_
               rw [runFixed_query]
               change (pure (h q) >>= fun v=>pure ((v,[]),u + 1))=_
               simp
             rw [hrun,probExpect_pure]
             simp only [List.nil_append,runFixed_map,probExpect_map]
             rw [ih (h q) (u + 1) F]
             let _ : ∀ ans : BitVec 256,Fintype (coinTree (k ans)).Space:=fun ans=>(coinTree (k ans)).fintype
             change ∑ c : (coinTree (k (h q))).Space,
                 (coinTree (k (h q))).dist c *
                   F ((play h (interactJobWith sJob ((coinTree (k (h q))).eval c))).2,
                      u + 1 + (play h (interactJobWith sJob ((coinTree (k (h q))).eval c))).1.length) =
               ∑ f : (ans : BitVec 256)→ (coinTree (k ans)).Space,
                 piPMF (fun ans=>(coinTree (k ans)).dist) f *
                   F ((play h (interactJobWith sJob (.askHash q fun ans=>(coinTree (k ans)).eval (f ans)))).2,
                      u + (play h (interactJobWith sJob (.askHash q fun ans=>(coinTree (k ans)).eval (f ans)))).1.length)
             have hplay : ∀ f : (ans : BitVec 256)→ (coinTree (k ans)).Space,
                 F ((play h (interactJobWith sJob (.askHash q fun ans=>(coinTree (k ans)).eval (f ans)))).2,
                    u + (play h (interactJobWith sJob (.askHash q fun ans=>(coinTree (k ans)).eval (f ans)))).1.length) =
                 F ((play h (interactJobWith sJob ((coinTree (k (h q))).eval (f (h q))))).2,
                    u + 1 + (play h (interactJobWith sJob ((coinTree (k (h q))).eval (f (h q))))).1.length):=by
               intro f
               change F ((play h (.ask q fun ans=>interactJobWith sJob ((coinTree (k ans)).eval (f ans)))).2,
                 u + (play h (.ask q fun ans=>interactJobWith sJob ((coinTree (k ans)).eval (f ans)))).1.length)=_
               rw [play_ask_eq,List.length_cons]
               congr 1
               congr 1
               omega
             simp_rw [hplay]
             exact (piPMF_marginal (fun ans=>(coinTree (k ans)).dist) (h q)
               (fun c=>F ((play h (interactJobWith sJob ((coinTree (k (h q))).eval c))).2,
                 u + 1 + (play h (interactJobWith sJob ((coinTree (k (h q))).eval c))).1.length))).symm
     | inr m =>
         let s:=play h (sJob m)
         have hrun : runFixed h ((genHandlers sProg (.inr m)).run) u =
             pure ((s.2,[⟨m,s.2⟩]),u + s.1.length):=by
           change runFixed h ((QueryImpl.withLogging (spec:=SigningSpec exactSizes)
             (fun msg=>(liftM (sProg msg) : OracleComp ShrincsGolf.World (Option Signature))) m).run) u=_
           rw [QueryImpl.run_withLogging_apply,runFixed_bind,runFixed_liftM_hash]
           obtain ⟨he,hc⟩:=hs m
           rw [he,hc,pure_bind,runFixed_pure]
         rw [hrun,probExpect_pure]
         simp only [List.singleton_append,runFixed_map,probExpect_map]
         let F' : (Option (Message × Signature) × SignLog) × Nat → ℝ≥0∞ :=
           fun p=>F ((p.1.1,(m,s.2) :: p.1.2),p.2)
         have hF' : (fun r : (Option (Forgery exactSizes) × SigningLog exactSizes) × Nat =>
             F ((toPairOpt r.1.1,toSignLog (⟨m,s.2⟩ :: r.1.2)),r.2)) =
             fun r => F' ((toPairOpt r.1.1, toSignLog r.1.2), r.2) := by
           funext r; rfl
         rw [hF',ih s.2 (u + s.1.length) F']
         let _ : ∀ out : Option (Bytes 2740), Fintype (coinTree (k out)).Space :=
           fun out=>(coinTree (k out)).fintype
         change ∑ c : (coinTree (k s.2)).Space,
             (coinTree (k s.2)).dist c *
               F (((play h (interactJobWith sJob ((coinTree (k s.2)).eval c))).2.1,
                    (m,s.2) :: (play h (interactJobWith sJob ((coinTree (k s.2)).eval c))).2.2),
                  u + s.1.length + (play h (interactJobWith sJob ((coinTree (k s.2)).eval c))).1.length) =
           ∑ f : (out : Option (Bytes 2740))→ (coinTree (k out)).Space,
             piPMF (fun out=>(coinTree (k out)).dist) f *
               F ((play h (interactJobWith sJob (.askSign m fun out=>(coinTree (k out)).eval (f out)))).2,
                  u + (play h (interactJobWith sJob (.askSign m fun out=>(coinTree (k out)).eval (f out)))).1.length)
         have hplay : ∀ f : (out : Option (Bytes 2740))→ (coinTree (k out)).Space,
             F ((play h (interactJobWith sJob (.askSign m fun out=>(coinTree (k out)).eval (f out)))).2,
                u + (play h (interactJobWith sJob (.askSign m fun out=>(coinTree (k out)).eval (f out)))).1.length) =
             F (((play h (interactJobWith sJob ((coinTree (k s.2)).eval (f s.2)))).2.1,
                 (m,s.2) :: (play h (interactJobWith sJob ((coinTree (k s.2)).eval (f s.2)))).2.2),
                u + s.1.length + (play h (interactJobWith sJob ((coinTree (k s.2)).eval (f s.2)))).1.length):=by
           intro f
           have hp:=play_interactWith_askSign sJob h m (fun out=>(coinTree (k out)).eval (f out))
           dsimp only at hp
           rw [hp,List.length_append,Nat.add_assoc]
         simp_rw [hplay]
         exact (piPMF_marginal (fun out=>(coinTree (k out)).dist) s.2
           (fun c=>F (((play h (interactJobWith sJob ((coinTree (k s.2)).eval c))).2.1,
             (m,s.2) :: (play h (interactJobWith sJob ((coinTree (k s.2)).eval c))).2.2),
             u + s.1.length + (play h (interactJobWith sJob ((coinTree (k s.2)).eval c))).1.length))).symm
theorem runFixed_interact_eq_coinTree
   (h : A156.Window.World) (sk : SecretKey)
   (a : OracleComp (ShrincsGolf.World + SigningSpec exactSizes) (Option (Forgery exactSizes)))
   (u : Nat) (F : (Option (Message × Signature) × SignLog) × Nat→ ℝ≥0∞) :
   let _ : Fintype (coinTree a).Space:=(coinTree a).fintype
   probExpect (runFixed h ((simulateQ (gameHandlers refPrograms sk) a).run) u)
     (fun r=>F ((toPairOpt r.1.1,toSignLog r.1.2),r.2)) =
   ∑ c : (coinTree a).Space,
     (coinTree a).dist c *
       F ((play h (interactJob sk ((coinTree a).eval c))).2,
          u + (play h (interactJob sk ((coinTree a).eval c))).1.length):=by
 have hs : ∀ m : Message,
     evalWithAnswerFn h (refPrograms .sign (sk,m))=(play h (A156.Frozen.signFull wirePack sk m)).2 ∧
     calls h (refPrograms .sign (sk,m))=(play h (A156.Frozen.signFull wirePack sk m)).1.length:=by
   intro m
   have hwp : A156.Frozen.Wire.pack=wirePack:=rfl
   have hboth:=refPrograms_sign h sk m
   rwa [hwp] at hboth
 have hgen:=runFixed_interact_gen h (fun m=>refPrograms .sign (sk,m))
   (A156.Frozen.signFull wirePack sk) hs a u F
 simp_rw [interactJobWith_eq] at hgen
 exact hgen
theorem runFixed_gameAt_eq_advDist (h : A156.Window.World) (sk : SecretKey)
   (adv : Adversary exactSizes) (Q : Nat) :
   Pr[fun r=>r.1=true∧r.2 ≤ Q | runFixed h (gameAt refPrograms sk adv) 0] =
     ∑ ω : AdvCoins adv,advDist adv ω *
       (if (play h (loggedGameJob sk (fixAdv adv ω))).2.won=true ∧
           (play h (loggedGameJob sk (fixAdv adv ω))).1.length ≤ Q then 1 else 0):=by
 let pk:=(play h (A156.Frozen.generate sk)).2
 let gLen:=(play h (A156.Frozen.generate sk)).1.length
 rw [probEvent_eq_probExpect]
 unfold gameAt
 rw [runFixed_bind,runFixed_liftM_hash]
 obtain ⟨hke,hkc⟩:=refPrograms_keygen h sk
 rw [hke,hkc,Nat.zero_add,pure_bind]
 dsimp only
 rw [runFixed_bind,probExpect_bind]
 let stepF : (Option (Message × Signature) × SignLog) × Nat → ℝ≥0∞ :=
   fun r =>
     match r.1.1 with
     | none=>0
     | some (m,sig) =>
         let ver:=play h (A156.Flow.verify concreteVerifier pk m sig)
         if (decide (A156.Early.LoggedForgery.WithinLifetime r.1.2) && ver.2 &&
             decide (¬ LogContains r.1.2 m sig))=true ∧
            r.2 + ver.1.length ≤ Q
         then 1 else 0
 trans (probExpect (runFixed h (interact refPrograms sk adv pk) gLen)
   (fun res=>stepF ((toPairOpt res.1.1,toSignLog res.1.2),res.2)))
 · apply congrArg (probExpect _)
   funext res
   rcases res with ⟨⟨(_ | ⟨m,sig⟩),slog⟩,u⟩
   · simp [stepF,toPairOpt,runFixed_pure,probExpect_pure]
   · dsimp only [stepF,toPairOpt,Option.map,pk]
     rw [runFixed_bind,runFixed_liftM_hash]
     have hcv : A156.Frozen.verifier=concreteVerifier:=rfl
     have hcf_eval : evalWithAnswerFn h (checkForgery refPrograms (play h (A156.Frozen.generate sk)).2 slog ⟨m,sig⟩) =
         ((play h (A156.Flow.verify concreteVerifier (play h (A156.Frozen.generate sk)).2 m sig)).2 &&
           decide (¬ slog.Contains m sig)):=by
       unfold checkForgery
       have hv1:=(refPrograms_verify h m (play h (A156.Frozen.generate sk)).2 sig).1
       rw [hcv] at hv1
       rw [evalWithAnswerFn_bind,hv1,evalWithAnswerFn_pure]
       cases (play h (A156.Flow.verify concreteVerifier (play h (A156.Frozen.generate sk)).2 m sig)).2 <;> rfl
     have hcf_calls : calls h (checkForgery refPrograms (play h (A156.Frozen.generate sk)).2 slog ⟨m,sig⟩) =
         (play h (A156.Flow.verify concreteVerifier (play h (A156.Frozen.generate sk)).2 m sig)).1.length:=by
       unfold checkForgery
       have hv2:=(refPrograms_verify h m (play h (A156.Frozen.generate sk)).2 sig).2
       rw [hcv] at hv2
       rw [calls_eq_log_length,A156.Yukon.log_bind,A156.Yukon.log_pure,List.append_nil,
           ← calls_eq_log_length]
       exact hv2
     rw [hcf_eval,hcf_calls,pure_bind,runFixed_pure,probExpect_pure]
     have hlife : decide (A156.Early.LoggedForgery.WithinLifetime (toSignLog slog)) =
         decide slog.WithinLifetime :=
       decide_eq_decide.mpr (toSignLog_withinLifetime_iff slog)
     have hcont : decide (¬ LogContains (toSignLog slog) m sig) =
         decide (¬ slog.Contains m sig) :=
       decide_eq_decide.mpr (not_congr (toSignLog_contains_iff slog m sig))
     rw [hlife,hcont,Bool.and_assoc]
     exact ite_congr rfl (fun _=>rfl) (fun _=>rfl)
 unfold interact
 rw [runFixed_interact_eq_coinTree h sk (adv pk) gLen stepF]
 have hmatch2 : ∀ ω : AdvCoins adv,
     (if (play h (loggedGameJob sk (fixAdv adv ω))).2.won=true ∧
         (play h (loggedGameJob sk (fixAdv adv ω))).1.length ≤ Q then 1 else 0) =
     stepF ((play h (interactJob sk ((coinTree (adv pk)).eval (ω pk)))).2,
            gLen + (play h (interactJob sk ((coinTree (adv pk)).eval (ω pk)))).1.length):=by
   intro ω
   cases hsub : (play h (interactJob sk (fixAdv adv ω pk))).2.1 with
   | none =>
       have hg:=loggedGame_none_no_verify sk h (fixAdv adv ω) hsub
       dsimp only at hg
       rw [hg]
       have hsub' : (play h (interactJob sk ((coinTree (adv pk)).eval (ω pk)))).2.1 = none := hsub
       rw [show ((play h (interactJob sk ((coinTree (adv pk)).eval (ω pk)))).2) =
           (none,(play h (interactJob sk ((coinTree (adv pk)).eval (ω pk)))).2.2) from
         Prod.ext hsub' rfl]
       simp [stepF]
   | some pair =>
       rcases pair with ⟨m,sig⟩
       have hg:=loggedGame_some_verify sk h (fixAdv adv ω) m sig hsub
       dsimp only at hg
       rw [hg]
       have hsub' : (play h (interactJob sk ((coinTree (adv pk)).eval (ω pk)))).2.1 = some (m, sig) := hsub
       rw [show ((play h (interactJob sk ((coinTree (adv pk)).eval (ω pk)))).2) =
           (some (m,sig),(play h (interactJob sk ((coinTree (adv pk)).eval (ω pk)))).2.2) from
         Prod.ext hsub' rfl]
       simp only [stepF,List.length_append,fixAdv,pk,gLen]
       exact ite_congr rfl (fun _=>rfl) (fun _=>rfl)
 simp_rw [hmatch2]
 let _ : ∀ p : PublicKey,Fintype (coinTree (adv p)).Space:=fun p=>(coinTree (adv p)).fintype
 exact (piPMF_marginal (fun p=>(coinTree (adv p)).dist) pk
   (fun c=>stepF ((play h (interactJob sk ((coinTree (adv pk)).eval c))).2,
     gLen + (play h (interactJob sk ((coinTree (adv pk)).eval c))).1.length))).symm
theorem mkSecret_seedOf_prfOf (sk : SecretKey) : mkSecret (seedOf sk) (prfOf sk)=sk:=by
 apply BitVec.eq_of_toNat_eq
 rw [mkSecret_toNat]
 unfold seedOf prfOf
 simp only [BitVec.extractLsb',BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,Nat.pow_zero,
  Nat.div_one]
 have hlt:=sk.isLt
 have hdiv : sk.toNat / 2 ^ 128 < 2 ^ 128:=by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 128),← Nat.pow_add]
  exact hlt
 rw [Nat.mod_eq_of_lt hdiv,Nat.mul_comm,Nat.div_add_mod]
theorem card_bitVec (n : Nat) : Fintype.card (BitVec n)=2 ^ n:=by
 have e : BitVec n ≃ Fin (2 ^ n) :=
   { toFun := fun b => ⟨b.toNat, b.isLt⟩
     invFun:=fun i=>BitVec.ofNat n i.val
     left_inv:=fun b=>BitVec.eq_of_toNat_eq (by
       simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt b.isLt])
     right_inv:=fun i=>Fin.ext (by
       simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt i.isLt]) }
 rw [Fintype.card_congr e,Fintype.card_fin]
def secretEquiv : SecretKey ≃ Key × Key where
 toFun sk:=(seedOf sk,prfOf sk)
 invFun p:=mkSecret p.1 p.2
 left_inv:=mkSecret_seedOf_prfOf
 right_inv p:=Prod.ext (seedOf_mkSecret p.1 p.2) (prfOf_mkSecret p.1 p.2)
theorem runFixed_game_eq_advDist (h : A156.Window.World) (adv : Adversary exactSizes) (Q : Nat) :
   Pr[fun r=>r.1=true∧r.2 ≤ Q | runFixed h (game refPrograms adv) 0] =
     ∑ ω : AdvCoins adv,advDist adv ω *
       (((2 ^ 128 : Nat) : ℝ≥0∞)⁻¹ *
         ∑ seed : Key,(((2 ^ 128 : Nat) : ℝ≥0∞)⁻¹ *
           ∑ k : Key,if LoggedWinInBudget seed (fixAdv adv ω) Q (h,k) then 1 else 0)):=by
 unfold game
 rw [runFixed_bind,runFixed_liftM_prob,probEvent_bind_eq_tsum]
 have hstep : ∀ sk : SecretKey,
     Pr[= (sk,0) | (fun a=>(a,0)) <$> ($ᵗ SecretKey : ProbComp SecretKey)] =
       (((2 ^ 256 : Nat) : ℝ≥0∞))⁻¹ := by
   intro sk
   rw [probOutput_map_injective _ (fun a b hab=>(Prod.mk.inj hab).1)]
   have hcard : Fintype.card SecretKey=2 ^ 256:=card_bitVec 256
   simp only [probOutput_uniformSample,hcard]
 have hsum : ∑' p : SecretKey × Nat,
       Pr[= p | (fun a=>(a,0)) <$> ($ᵗ SecretKey : ProbComp SecretKey)] *
         Pr[fun r=>r.1=true∧r.2 ≤ Q | runFixed h (gameAt refPrograms p.1 adv) p.2] =
     ∑ sk : SecretKey,(((2 ^ 256 : Nat) : ℝ≥0∞))⁻¹ *
       Pr[fun r=>r.1=true∧r.2 ≤ Q | runFixed h (gameAt refPrograms sk adv) 0]:=by
   rw [ENNReal.tsum_prod']
   rw [tsum_fintype (L:=SummationFilter.unconditional SecretKey)]
   apply Finset.sum_congr rfl
   intro sk _
   rw [tsum_eq_single 0]
   · rw [hstep sk]
   · intro n hn
     have hz : Pr[= (sk,n) | (fun a=>(a,0)) <$> ($ᵗ SecretKey : ProbComp SecretKey)]=0:=by
       rw [probOutput_map_eq_tsum]
       apply ENNReal.tsum_eq_zero.mpr
       intro a
       have hne : (sk,n) ≠ (a,0):=fun heq=>hn (Prod.mk.inj heq).2
       simp [hne]
     simp [hz]
 rw [hsum]
 simp_rw [runFixed_gameAt_eq_advDist h _ adv Q]
 have hreidx : ∑ sk : SecretKey,(((2 ^ 256 : Nat) : ℝ≥0∞))⁻¹ *
       (∑ ω : AdvCoins adv,advDist adv ω *
         (if (play h (loggedGameJob sk (fixAdv adv ω))).2.won=true ∧
             (play h (loggedGameJob sk (fixAdv adv ω))).1.length ≤ Q then 1 else 0)) =
     ∑ p : Key × Key,(((2 ^ 256 : Nat) : ℝ≥0∞))⁻¹ *
       (∑ ω : AdvCoins adv,advDist adv ω *
         (if LoggedWinInBudget p.1 (fixAdv adv ω) Q (h,p.2) then 1 else 0)):=by
   refine Fintype.sum_equiv secretEquiv
     (fun sk=>(((2 ^ 256 : Nat) : ℝ≥0∞))⁻¹ *
       (∑ ω : AdvCoins adv,advDist adv ω *
         (if (play h (loggedGameJob sk (fixAdv adv ω))).2.won=true ∧
             (play h (loggedGameJob sk (fixAdv adv ω))).1.length ≤ Q then 1 else 0)))
     (fun p=>(((2 ^ 256 : Nat) : ℝ≥0∞))⁻¹ *
       (∑ ω : AdvCoins adv,advDist adv ω *
         (if LoggedWinInBudget p.1 (fixAdv adv ω) Q (h,p.2) then 1 else 0)))
     (fun sk => ?_)
   refine congrArg ((((2 ^ 256 : Nat) : ℝ≥0∞))⁻¹ * ·) ?_
   apply Finset.sum_congr rfl
   intro ω _
   refine congrArg (advDist adv ω * ·) ?_
   refine ite_congr ?_ (fun _=>rfl) (fun _=>rfl)
   have hsk : mkSecret (secretEquiv sk).1 (secretEquiv sk).2=sk:=mkSecret_seedOf_prfOf sk
   unfold LoggedWinInBudget
   dsimp only
   rw [hsk]
 rw [hreidx]
 have h256 : (((2 ^ 256 : Nat) : ℝ≥0∞))⁻¹ =
     (((2 ^ 128 : Nat) : ℝ≥0∞))⁻¹ * (((2 ^ 128 : Nat) : ℝ≥0∞))⁻¹ := by
   have hpow : (2 ^ 256 : Nat)=2 ^ 128 * 2 ^ 128:=by rw [← Nat.pow_add]
   have hne : ((2 ^ 128 : Nat) : ℝ≥0∞) ≠ 0:=Nat.cast_ne_zero.mpr (Nat.two_pow_pos 128).ne'
   rw [hpow,Nat.cast_mul,ENNReal.mul_inv (Or.inl hne) (Or.inl (ENNReal.natCast_ne_top _))]
 simp_rw [Finset.mul_sum]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro ω _
 rw [Fintype.sum_prod_type]
 simp_rw [h256,mul_assoc,← mul_left_comm (advDist adv ω)]
end A156.Early.CoinsLift
end
end
section
noncomputable section
namespace A156.OracleCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open A156.Support A156.Supply A156.TopSep
open A156.P2 (ratSum ratSum_nonneg ratSum_cons ratSum_nil mgfLe)
open scoped ENNReal Classical
local notation "W" => A156.Window.World
def up (a : Rat) : ℝ≥0∞ := ENNReal.ofReal (a : ℝ)
theorem up_nondec {a b : Rat} (h : a ≤ b) : up a ≤ up b :=
  ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr h)
theorem up_add {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : up (a+b)=up a + up b:=by
  rw [up,Rat.cast_add,ENNReal.ofReal_add (Rat.cast_nonneg.mpr ha) (Rat.cast_nonneg.mpr hb)]
  rfl
theorem up_mul {a : Rat} (ha : 0 ≤ a) (b : Rat) : up (a*b)=up a * up b:=by
  rw [up,Rat.cast_mul,ENNReal.ofReal_mul (Rat.cast_nonneg.mpr ha)]
  rfl
theorem up_nat (n : Nat) : up n=n:=by
 rw [up,Rat.cast_natCast,ENNReal.ofReal_natCast]
theorem up_pow {a : Rat} (ha : 0 ≤ a) (n : Nat) : up (a^n)=(up a)^n:=by
  rw [up,Rat.cast_pow,ENNReal.ofReal_pow (Rat.cast_nonneg.mpr ha)]
  rfl
theorem up_sum {X : Type} (L : List X) (w : X→ Rat) (hw : ∀ x,0 ≤ w x) :
    up (ratSum L w)=(L.map fun x=>up (w x)).sum:=by
  induction L with
  | nil=>simp [ratSum_nil,up]
  | cons x L ih =>
    rw [ratSum_cons,up_add (hw x) (ratSum_nonneg L w (fun y _=>hw y)),ih,
      List.map_cons,List.sum_cons]
theorem ev_uniform {X : Type} [Fintype X] [SampleableType X]
    (w : X→ Rat) (hw : ∀ x,0 ≤ w x) :
    expectedValue ($ᵗ X : ProbComp X) (fun x=>up (w x)) =
      up (ratSum (Finset.univ : Finset X).toList w) / Fintype.card X:=by
  rw [expectedValue_def,tsum_fintype,up_sum _ w hw,Finset.sum_map_toList,
    ENNReal.div_eq_inv_mul,Finset.mul_sum]
  simp only [probOutput_uniformSample]
theorem uniform_budget {X : Type} [Fintype X] [SampleableType X] [Nonempty X]
    (w : X→ Rat) (hw : ∀ x,0 ≤ w x)
    (B : Nat) (bound : ratSum (Finset.univ : Finset X).toList w ≤
       (B : Rat) * ((Finset.univ : Finset X).toList.length : Rat)) :
    expectedValue ($ᵗ X : ProbComp X) (fun x=>up (w x)) ≤ B:=by
  rw [ev_uniform w hw,ENNReal.div_le_iff (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
      (ENNReal.natCast_ne_top _)]
  have lifted:=up_nondec bound
  rw [up_mul (Nat.cast_nonneg B),up_nat,Finset.length_toList,Finset.card_univ,up_nat] at lifted
  exact lifted
end A156.OracleCost
end
end
section
noncomputable section
namespace A156.OracleCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open A156.Support A156.Supply A156.TopSep
open A156.P2 (ratSum ratSum_nonneg ratSum_cons ratSum_nil mgfLe)
open scoped ENNReal Classical
local notation "W" => A156.Window.World
open A156.P2 (TARGET_MGF zSignHi zKeyHi zSignHi_ge_budget zKeyHi_ge_budget
 zSignHi_nonneg zKeyHi_nonneg)
def charge (budget n : Nat) : ℝ≥0∞ :=
 (2 : ℝ≥0∞) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) * (n : ℝ) / budget)
theorem target : (TARGET_MGF : ℝ≥0∞)=(2 : ℝ≥0∞) ^ COMPRESSION_TAIL_PARAMETER:=by
 norm_num [TARGET_MGF,COMPRESSION_TAIL_PARAMETER]
theorem base (b : Nat) (pos : 0 < b) (z : Rat) (hz : 0 ≤ z)
  (cert : (TARGET_MGF : Rat) ≤ z^b) :
  (2 : ℝ≥0∞) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / b) ≤ up z:=by
 have hr : 0 < (b : ℝ):=Nat.cast_pos.mpr pos
 apply (ENNReal.rpow_le_rpow_iff hr).mp
 rw [← ENNReal.rpow_mul,div_mul_cancel₀ _ hr.ne',ENNReal.rpow_natCast,
  ENNReal.rpow_natCast,← target,← up_nat,← up_pow hz]
 exact up_nondec cert
theorem majorant (b : Nat) (pos : 0 < b) (z : Rat) (hz : 0 ≤ z)
  (cert : (TARGET_MGF : Rat) ≤ z^b) (n : Nat) :
  charge b n ≤ up (z^n):=by
 rw [charge,← div_mul_eq_mul_div,ENNReal.rpow_mul,ENNReal.rpow_natCast,up_pow hz]
 exact ENNReal.pow_le_pow_left (base b pos z hz cert)
theorem key_weight (n : Nat) : charge BUDGET_KEYGEN n ≤ up (zKeyHi ^ n) :=
 majorant _ (by decide) zKeyHi zKeyHi_nonneg zKeyHi_ge_budget n
theorem sign_weight (n : Nat) : charge BUDGET_SIGN n ≤ up (zSignHi ^ n) :=
 majorant _ (by decide) zSignHi zSignHi_nonneg zSignHi_ge_budget n
end A156.OracleCost
end
end
section
noncomputable section
namespace A156.OracleCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open A156.Support A156.Supply A156.TopSep
open A156.P2 (ratSum ratSum_nonneg ratSum_cons ratSum_nil mgfLe)
open scoped ENNReal Classical
local notation "W" => A156.Window.World
open A156.Eager (footprint extend tableDraw tableSampler hashEager table_perm)
theorem ev_eager {A : Type} (p : OracleComp HashSpec A) (D : Finset Query)
    (cover : footprint p ⊆ D) (w : A→ ℝ≥0∞) :
    expectedValue (withRandomOracle p) w =
    expectedValue (tableDraw D) (fun f=>w (evalWithAnswerFn (extend D ∅ f) p)):=by
  trans expectedValue (do
    let g ← tableDraw D
    pure (evalWithAnswerFn (extend D ∅ g) p)) w
  · apply tsum_congr
    intro x
    rw [probOutput_def,probOutput_def,withRandomOracle,hashEager p D cover]
  · rw [expectedValue_bind]
    simp only [expectedValue_pure]
theorem table_budget (D : Finset Query) (w : W→ Rat) (hw : ∀ x,0 ≤ w x) (B : Nat)
   (bound : ratSum (allTables (fun _=>0) D.toList) w ≤
      (B : Rat) * ((allTables (fun _=>0) D.toList).length : Rat)) :
   expectedValue (tableDraw D) (fun f=>up (w (extend D ∅ f))) ≤ B:=by
 have eq:=table_perm D
 rw [← ratSum_perm eq w,ratSum_map,← eq.length_eq,List.length_map] at bound
 let _ : SampleableType (D→ BitVec 256):=tableSampler D
 exact uniform_budget (fun f=>w (extend D ∅ f)) (fun f=>hw _) B bound
theorem oracle_bound {A : Type} (p : OracleComp HashSpec A) (w : A→ ℝ≥0∞)
    (S : List Query) (z : W) (r : W→ Rat) (B : Nat)
    (nonneg : ∀ g,0 ≤ r g) (dep : DependsOnlyOn S r)
    (point : ∀ h : Hash,w (evalWithAnswerFn h p) ≤ up (r h))
    (cap : ratSum (allTables z S) r ≤ (B : Rat) * ((allTables z S).length : Rat)) :
    expectedValue (withRandomOracle p) w ≤ B:=by
  let D:=footprint p ∪ S.toFinset
  have inc : S ⊆ D.toList:=fun _ hq =>
    Finset.mem_toList.mpr (Finset.mem_union_right _ (List.mem_toFinset.mpr hq))
  rw [ev_eager p D Finset.subset_union_left]
  exact (expectedValue_mono _ (fun f=>point (extend D ∅ f))).trans
    (table_budget D r nonneg B (ratSum_of_subsupport inc dep _ z _ cap))
end A156.OracleCost
end
end
section
noncomputable section
namespace A156.Early.SecurityTransport
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open A156.Trace A156.Flow A156.Frozen A156.Sampling A156.Support A156.Frequency
open A156.Paid (Signature link)
open A156.Yukon A156.Early.KeyHiding A156.Early.StoppedPrefix A156.Early.PaxInterface
open A156.Early.LoggedForgery A156.Early.CoinsLift
open scoped BigOperators ENNReal Classical
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 A156.Port.reference A156.Yukon.oracle A156.Eager.tableDraw A156.Eager.extend stoppedDomain
theorem matches_program_eval_and_calls {i : A156.Yukon.Implementation} (ok : A156.Yukon.Matches i)
    (h : A156.Window.World) (p : Program) (input : Input exactSizes p) :
    evalWithAnswerFn h ((machinePrograms (submitted i) : Programs exactSizes) p input) =
      evalWithAnswerFn h (refPrograms p input) ∧
    calls h ((machinePrograms (submitted i) : Programs exactSizes) p input) =
      calls h (refPrograms p input):=by
  cases p with
  | keygen =>
      have hm:=ok h (.keygen input)
      have hlog:=congrArg Prod.fst hm
      have hout:=congrArg Prod.snd hm
      dsimp only at hlog hout
      have hret : (evalWithAnswerFn h (machineRun i (.keygen input))).output.map
          (A156.Yukon.returned (.keygen input)) =
          (evalWithAnswerFn h (machineRun i (.keygen input))).output:=by
        cases (evalWithAnswerFn h (machineRun i (.keygen input))).output <;> rfl
      rw [hret] at hout
      obtain ⟨he,hc⟩:=oracle_eval_and_calls h (A156.Port.reference (.keygen input))
      refine ⟨?_,?_⟩
      · change evalWithAnswerFn h ((·.output) <$> machineRun i (.keygen input)) =
          evalWithAnswerFn h (A156.Yukon.oracle (A156.Port.reference (.keygen input)))
        rw [evalWithAnswerFn_map,hout,he]
      · change calls h ((·.output) <$> machineRun i (.keygen input)) =
          calls h (A156.Yukon.oracle (A156.Port.reference (.keygen input)))
        rw [calls_eq_log_length,A156.Yukon.log_map,hlog,hc]
  | sign =>
      rcases input with ⟨sk,m⟩
      have hm:=ok h (.sign sk m)
      have hlog:=congrArg Prod.fst hm
      have hout:=congrArg Prod.snd hm
      dsimp only at hlog hout
      have hret : (evalWithAnswerFn h (machineRun i (.sign sk m))).output.map
          (A156.Yukon.returned (.sign sk m)) =
          (evalWithAnswerFn h (machineRun i (.sign sk m))).output:=by
        cases (evalWithAnswerFn h (machineRun i (.sign sk m))).output <;> rfl
      rw [hret] at hout
      obtain ⟨he,hc⟩:=oracle_eval_and_calls h (A156.Port.reference (.sign sk m))
      refine ⟨?_,?_⟩
      · change evalWithAnswerFn h ((·.output) <$> machineRun i (.sign sk m)) =
          evalWithAnswerFn h (A156.Yukon.oracle (A156.Port.reference (.sign sk m)))
        rw [evalWithAnswerFn_map,hout,he]
      · change calls h ((·.output) <$> machineRun i (.sign sk m)) =
          calls h (A156.Yukon.oracle (A156.Port.reference (.sign sk m)))
        rw [calls_eq_log_length,A156.Yukon.log_map,hlog,hc]
  | verify =>
      rcases input with ⟨m,pk,sig⟩
      have hm:=ok h (.verify m pk sig)
      have hlog:=congrArg Prod.fst hm
      have hout:=congrArg Prod.snd hm
      dsimp only at hlog hout
      have hret : (evalWithAnswerFn h (machineRun i (.verify m pk sig))).output.map
          (A156.Yukon.returned (.verify m pk sig)) =
          (evalWithAnswerFn h (machineRun i (.verify m pk sig))).output:=by
        cases (evalWithAnswerFn h (machineRun i (.verify m pk sig))).output <;> rfl
      rw [hret] at hout
      obtain ⟨he,hc⟩:=oracle_eval_and_calls h (A156.Port.reference (.verify m pk sig))
      refine ⟨?_,?_⟩
      · change evalWithAnswerFn h ((·.output) <$> machineRun i (.verify m pk sig)) =
          evalWithAnswerFn h (A156.Yukon.oracle (A156.Port.reference (.verify m pk sig)))
        rw [evalWithAnswerFn_map,hout,he]
      · change calls h ((·.output) <$> machineRun i (.verify m pk sig)) =
          calls h (A156.Yukon.oracle (A156.Port.reference (.verify m pk sig)))
        rw [calls_eq_log_length,A156.Yukon.log_map,hlog,hc]
private theorem hash_liftM_runFixed {α : Type} (h : A156.Window.World)
    {c₁ c₂ : OracleComp HashSpec α}
    (he : evalWithAnswerFn h c₁ = evalWithAnswerFn h c₂)
    (hc : calls h c₁ = calls h c₂) (u : Nat) :
    runFixed h (liftM c₁ : OracleComp ShrincsGolf.World α) u =
      runFixed h (liftM c₂ : OracleComp ShrincsGolf.World α) u:=by
  rw [runFixed_liftM_hash,runFixed_liftM_hash,he,hc]
private theorem programs_interact_runFixed {P₁ P₂ : Programs exactSizes}
    (h : A156.Window.World)
    (hprog : ∀ (p : Program) (input : Input exactSizes p),
      evalWithAnswerFn h (P₁ p input)=evalWithAnswerFn h (P₂ p input) ∧
      calls h (P₁ p input)=calls h (P₂ p input))
    (sk : SecretKey) {α : Type}
    (a : OracleComp (ShrincsGolf.World + SigningSpec exactSizes) α) (u : Nat) :
    runFixed h ((simulateQ (gameHandlers P₁ sk) a).run) u =
      runFixed h ((simulateQ (gameHandlers P₂ sk) a).run) u:=by
  induction a using OracleComp.inductionOn generalizing u with
  | pure x =>
      simp only [simulateQ_pure,WriterT.run_pure,runFixed_pure]
  | query_bind t k ih =>
      simp only [simulateQ_bind,simulateQ_spec_query,WriterT.run_bind,runFixed_bind]
      have hhead : runFixed h ((gameHandlers P₁ sk t).run) u =
          runFixed h ((gameHandlers P₂ sk t).run) u:=by
        cases t with
        | inl wq=>rfl
        | inr msg =>
            change runFixed h ((signingOracle P₁ sk msg).run) u =
              runFixed h ((signingOracle P₂ sk msg).run) u
            rw [signingOracle,signingOracle,
                QueryImpl.run_withLogging_apply,QueryImpl.run_withLogging_apply,
                runFixed_bind,runFixed_bind]
            obtain ⟨he,hc⟩:=hprog .sign (sk,msg)
            exact congrFun (congrArg Bind.bind (hash_liftM_runFixed h he hc u)) _
      rw [hhead]
      apply bind_congr
      intro step
      rw [runFixed_map,runFixed_map,ih step.1.1 step.2]
private theorem programs_checkForgery_runFixed {P₁ P₂ : Programs exactSizes}
    (h : A156.Window.World)
    (hprog : ∀ (p : Program) (input : Input exactSizes p),
      evalWithAnswerFn h (P₁ p input)=evalWithAnswerFn h (P₂ p input) ∧
      calls h (P₁ p input)=calls h (P₂ p input))
    (pk : PublicKey) (log : SigningLog exactSizes) (forgery : Forgery exactSizes) (u : Nat) :
    runFixed h (liftM (checkForgery P₁ pk log forgery)) u =
      runFixed h (liftM (checkForgery P₂ pk log forgery)) u:=by
  unfold checkForgery
  rw [liftM_bind,liftM_bind,runFixed_bind,runFixed_bind]
  obtain ⟨he,hc⟩:=hprog .verify (forgery.message,pk,forgery.signature)
  rw [hash_liftM_runFixed h he hc u]
private theorem programs_game_runFixed_congr (P₁ P₂ : Programs exactSizes)
  (h : A156.Window.World)
  (hprog : ∀ (p : Program) (input : Input exactSizes p),
   evalWithAnswerFn h (P₁ p input)=evalWithAnswerFn h (P₂ p input) ∧
   calls h (P₁ p input)=calls h (P₂ p input))
  (adv : Adversary exactSizes) :
  runFixed h (game P₁ adv) 0=runFixed h (game P₂ adv) 0:=by
 unfold game gameAt
 rw [runFixed_bind,runFixed_bind]
 apply bind_congr
 intro skStep
 rw [runFixed_bind,runFixed_bind]
 obtain ⟨hke,hkc⟩:=hprog .keygen skStep.1
 rw [hash_liftM_runFixed h hke hkc skStep.2]
 apply bind_congr
 intro pkStep
 cases pkStep.1 with
 | none=>rfl
 | some pk =>
   dsimp only
   rw [runFixed_bind,runFixed_bind]
   unfold interact
   rw [programs_interact_runFixed h hprog skStep.1 (adv pk) pkStep.2]
   apply bind_congr
   intro resStep
   cases resStep.1.1 with
   | none=>rfl
   | some forgery =>
     dsimp only
     rw [runFixed_bind,runFixed_bind,
       programs_checkForgery_runFixed h hprog pk resStep.1.2 forgery resStep.2]
theorem matches_game_runFixed {i : A156.Yukon.Implementation} (ok : A156.Yukon.Matches i)
    (h : A156.Window.World) (adv : Adversary exactSizes) :
    runFixed h (game (machinePrograms (submitted i)) adv) 0 =
      runFixed h (game refPrograms adv) 0 :=
  programs_game_runFixed_congr (machinePrograms (submitted i)) refPrograms h
    (matches_program_eval_and_calls ok h) adv
theorem matches_experiment_eq {i : A156.Yukon.Implementation} (ok : A156.Yukon.Matches i)
    (adv : Adversary exactSizes) :
    𝒮[(submitted i).securityExperiment adv] = 𝒮[experiment refPrograms adv]:=by
  rw [← machine_experiment (submitted i) adv]
  unfold experiment
  exact counted_ext _ _ (fun h=>congrArg evalSPMF (matches_game_runFixed ok h adv))
theorem matches_probEvent_eq {i : A156.Yukon.Implementation} (ok : A156.Yukon.Matches i)
    (adv : Adversary exactSizes) (E : Bool × Nat→ Prop) :
    Pr[E | (submitted i).securityExperiment adv]=Pr[E | experiment refPrograms adv] :=
  probEvent_congr' (fun _ _ => Iff.rfl) (matches_experiment_eq ok adv)
theorem loggedWinInBudget_supported (seed k : Key) (A : Key→ SignAdv) (Q : Nat) :
   A156.Eager.supported (loggedDomain seed A Q)
     (fun h=>LoggedWinInBudget seed A Q (h,k)):=by
 intro g h hagr
 let z : A156.Window.World:=fun _=>0
 have hres_eq : A156.Support.restrict z (loggedDomain seed A Q) h =
     A156.Support.restrict z (loggedDomain seed A Q) g:=by
   funext q
   unfold A156.Support.restrict
   by_cases hq : q ∈ loggedDomain seed A Q
   · rw [if_pos hq,if_pos hq,hagr q hq]
   · rw [if_neg hq,if_neg hq]
 have hp_h:=(loggedWorlds_preserves_game seed z A Q k h).2.2.2.2
 have hp_g:=(loggedWorlds_preserves_game seed z A Q k g).2.2.2.2
 dsimp only
 rw [← hp_h,hres_eq,hp_g]
private theorem words_nodup (n : Nat) : (A156.Support.words n).Nodup:=by
 unfold A156.Support.words
 exact (List.nodup_finRange (2 ^ n)).map fun a b hab=>by
  simpa only [BitVec.toFin_ofFin] using congrArg BitVec.toFin hab
private theorem words_length (n : Nat) : (A156.Support.words n).length=2 ^ n:=by
 simp [A156.Support.words]
private theorem list_map_sum_eq_finset_sum {α : Type*} [DecidableEq α]
    (l : List α) (hl : l.Nodup) (f : α → Nat) :
    (l.map f).sum = ∑ x ∈ l.toFinset,f x:=by
  induction l with
  | nil=>simp
  | cons a t ih =>
      rw [List.nodup_cons] at hl
      simp [List.toFinset_cons,Finset.sum_insert,hl.1,ih hl.2]
private theorem sum_mass_eq_prodList (X : List A156.Window.World)
  (P : A156.Window.World × Key→ Prop) :
  ∑ k : Key,(A156.Frequency.mass X (fun h=>P (h,k)) : ℝ≥0∞) =
   (A156.Frequency.mass (prodList X (A156.Support.words 128)) P : ℝ≥0∞):=by
 have hnat : ∑ k : Key,A156.Frequency.mass X (fun h=>P (h,k)) =
   A156.Frequency.mass (prodList X (A156.Support.words 128)) P:=by
  have huniv : (A156.Support.words 128).toFinset=(Finset.univ : Finset Key):=by
   ext k
   simp [A156.Support.word]
  rw [← huniv,← list_map_sum_eq_finset_sum (A156.Support.words 128) (words_nodup 128)]
  exact (A156.Early.KeyHiding.mass_prodList_swap X (A156.Support.words 128) P).symm
 rw [← Nat.cast_sum,hnat]
private theorem avg_over_k_eq_prodList (X : List A156.Window.World)
  (P : A156.Window.World × Key→ Prop) :
  (((2 ^ 128 : Nat) : ℝ≥0∞))⁻¹ *
   ∑ k : Key,(A156.Frequency.mass X (fun h=>P (h,k)) : ℝ≥0∞) / (X.length : ℝ≥0∞) =
  (A156.Frequency.mass (prodList X (A156.Support.words 128)) P : ℝ≥0∞) /
   ((prodList X (A156.Support.words 128)).length : ℝ≥0∞):=by
 have hlen : ((prodList X (A156.Support.words 128)).length : ℝ≥0∞) =
   (X.length : ℝ≥0∞) * ((2 ^ 128 : Nat) : ℝ≥0∞):=by
  rw [A156.Early.KeyHiding.prodList_length,words_length 128,Nat.cast_mul]
 have h2ne : ((2 ^ 128 : Nat) : ℝ≥0∞) ≠ 0:=Nat.cast_ne_zero.mpr (Nat.two_pow_pos 128).ne'
 simp_rw [div_eq_mul_inv]
 rw [hlen,← Finset.sum_mul,sum_mass_eq_prodList,
   ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inr h2ne)]
 simp only [mul_comm,mul_assoc]
private theorem sum_mul_left_pull {ι : Type*} [Fintype ι] (a : ℝ≥0∞) (p f : ι → ℝ≥0∞) :
    ∑ i : ι,p i * (a * f i)=a * ∑ i : ι,p i * f i:=by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _=>mul_left_comm _ _ _
private theorem sum_pull_weighted_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ≥0∞) (w : κ → ℝ≥0∞) (f : ι → κ → ℝ≥0∞) :
    ∑ i : ι,p i * ∑ j : κ,w j * f i j = ∑ j : κ,w j * ∑ i : ι,p i * f i j:=by
  trans ∑ i : ι,∑ j : κ,p i * (w j * f i j)
  · exact Finset.sum_congr rfl fun i _=>Finset.mul_sum _ _ _
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _=>sum_mul_left_pull (w j) p (fun i=>f i j)
private theorem sum_pull_const_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ≥0∞) (a : ℝ≥0∞) (f : ι → κ → ℝ≥0∞) :
    ∑ i : ι,p i * (a * ∑ j : κ,f i j)=a * ∑ j : κ,∑ i : ι,p i * f i j:=by
  rw [sum_mul_left_pull]
  refine congrArg (a * ·) ?_
  trans ∑ i : ι,∑ j : κ,p i * f i j
  · exact Finset.sum_congr rfl fun i _=>Finset.mul_sum _ _ _
  · exact Finset.sum_comm
private def transportDomain (adv : Adversary exactSizes) (Q : Nat) : Finset A156.Window.Query :=
 worldFootprint (game refPrograms adv) ∪
  Finset.univ.biUnion (fun ω : AdvCoins adv =>
   Finset.univ.biUnion (fun seed : Key=>(loggedDomain seed (fixAdv adv ω) Q).toFinset))
private theorem worldFootprint_subset_transportDomain (adv : Adversary exactSizes) (Q : Nat) :
  worldFootprint (game refPrograms adv) ⊆ transportDomain adv Q :=
 Finset.subset_union_left
private theorem loggedDomain_subset_transportDomain (adv : Adversary exactSizes) (Q : Nat)
  (ω : AdvCoins adv) (seed : Key) :
  ∀ q ∈ loggedDomain seed (fixAdv adv ω) Q,q ∈ (transportDomain adv Q).toList:=by
 intro q hq
 rw [Finset.mem_toList]
 simp only [transportDomain,Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and,
  List.mem_toFinset]
 exact Or.inr ⟨ω,seed,hq⟩
attribute [local irreducible] transportDomain
theorem ref_experiment_eq_logged_expectation (adv : Adversary exactSizes) (Q : Nat)
   (z : A156.Window.World) :
   Pr[fun (won,calls)=>won=true∧calls ≤ Q | experiment refPrograms adv] =
     ∑ ω : AdvCoins adv,advDist adv ω *
       (((2 ^ 128 : Nat) : ℝ≥0∞)⁻¹ *
         ∑ seed : Key,
           let W:=prodList (loggedWorlds seed z (fixAdv adv ω) Q) (A156.Support.words 128)
           (A156.Frequency.mass W (LoggedWinInBudget seed (fixAdv adv ω) Q) : ℝ≥0∞) /
             (W.length : ℝ≥0∞)):=by
 let D_big : Finset A156.Window.Query:=transportDomain adv Q
 rw [experiment_probEvent_eager refPrograms adv D_big (worldFootprint_subset_transportDomain adv Q)]
 simp_rw [runFixed_game_eq_advDist _ adv Q]
 rw [sum_pull_weighted_sum]
 apply Finset.sum_congr rfl
 intro ω _
 refine congrArg (advDist adv ω * ·) ?_
 rw [sum_pull_const_sum]
 refine congrArg ((((2 ^ 128 : Nat) : ℝ≥0∞))⁻¹ * ·) ?_
 apply Finset.sum_congr rfl
 intro seed _
 rw [← avg_over_k_eq_prodList (loggedWorlds seed z (fixAdv adv ω) Q)
   (LoggedWinInBudget seed (fixAdv adv ω) Q)]
 rw [sum_pull_const_sum]
 refine congrArg ((((2 ^ 128 : Nat) : ℝ≥0∞))⁻¹ * ·) ?_
 apply Finset.sum_congr rfl
 intro k _
 have hprob : ∑ g : D_big→ BitVec 256,
     Pr[= g | A156.Eager.tableDraw D_big] *
       (if LoggedWinInBudget seed (fixAdv adv ω) Q (A156.Eager.extend D_big ∅ g,k) then 1 else 0) =
     Pr[fun g=>LoggedWinInBudget seed (fixAdv adv ω) Q (A156.Eager.extend D_big ∅ g,k) |
       A156.Eager.tableDraw D_big]:=by
   rw [probEvent_eq_probExpect,probExpect,tsum_fintype]
 rw [hprob,A156.Eager.table_event D_big (P:=fun h=>LoggedWinInBudget seed (fixAdv adv ω) Q (h,k))]
 have hbal : ∀ q ∈ loggedDomain seed (fixAdv adv ω) Q,
     A156.Frequency.Balanced (A156.Support.allTables (fun _=>0) D_big.toList) q :=
   fun q hq=>A156.Support.balanced (fun _=>0)
     (loggedDomain_subset_transportDomain adv Q ω seed q hq)
 exact A156.Eager.balanced_fraction
   (A156.Support.allTables (fun _=>0) D_big.toList) z
   (loggedDomain seed (fixAdv adv ω) Q)
   (fun h=>LoggedWinInBudget seed (fixAdv adv ω) Q (h,k))
   (A156.Support.not_empty (fun _=>0) D_big.toList)
   hbal
   (loggedWinInBudget_supported seed k (fixAdv adv ω) Q)
theorem submitted_experiment_eq_logged_expectation {i : A156.Yukon.Implementation}
    (ok : A156.Yukon.Matches i) (adv : Adversary exactSizes) (Q : Nat)
    (z : A156.Window.World) :
    Pr[fun (won,calls)=>won=true∧calls ≤ Q | (submitted i).securityExperiment adv] =
      ∑ ω : AdvCoins adv,advDist adv ω *
        (((2 ^ 128 : Nat) : ℝ≥0∞)⁻¹ *
          ∑ seed : Key,
            let W:=prodList (loggedWorlds seed z (fixAdv adv ω) Q) (A156.Support.words 128)
            (A156.Frequency.mass W (LoggedWinInBudget seed (fixAdv adv ω) Q) : ℝ≥0∞) /
              (W.length : ℝ≥0∞)):=by
  rw [matches_probEvent_eq ok]
  exact ref_experiment_eq_logged_expectation adv Q z
end A156.Early.SecurityTransport
end
end
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 22000
set_option maxRecDepth 35000
section
noncomputable section
namespace A156.HiddenSeed
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open A156.Trace A156.Flow A156.Frozen A156.Sampling A156.Support A156.Frequency
open A156.Yukon A156.Early.KeyHiding A156.Early.StoppedPrefix
open A156.Early.LoggedForgery A156.Early.CoinsLift A156.Early.SecurityTransport
open scoped BigOperators ENNReal Classical
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 A156.Port.reference A156.Yukon.oracle A156.Eager.tableDraw A156.Eager.extend
 loggedGameJob
def worlds (z : Window.World) (Q : Nat) (A : Key→ SignAdv) (seed : Key) :=
 prodList (loggedWorlds seed z A Q) (Support.words 128)
theorem positive (z : Window.World) (Q : Nat) (A : Key→ SignAdv) (seed : Key) :
  0 < (worlds z Q A seed).length:=loggedWorlds_prod_nonempty seed z A Q
def win (z : Window.World) (Q : Nat) (A : Key→ SignAdv) : ℝ≥0∞ :=
 (((2 ^ 128 : Nat) : ℝ≥0∞))⁻¹ * ∑ seed : Key,
  let W:=worlds z Q A seed
  (mass W (LoggedWinInBudget seed A Q) : ℝ≥0∞) / (W.length : ℝ≥0∞)
def Needed (z : Window.World) : Prop :=
 ∀ Q : Nat,381615 ≤ Q→ Q ≤ 2^127→ ∀ A : Key→ SignAdv,
  win z Q A ≤ (Q : ℝ≥0∞) / 2^SECURITY_BITS
end A156.HiddenSeed
end
end
section
noncomputable section
namespace A156.HiddenSeed.Reliability
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open A156.Trace A156.Flow A156.Frozen A156.Sampling A156.Support A156.Frequency
open A156.Yukon A156.Early.Weighted A156.Early.KeyHiding A156.Early.StoppedPrefix
open A156.Early.LoggedForgery A156.Early.CoinsLift A156.Early.SecurityTransport
open scoped BigOperators ENNReal Classical
private theorem play_ask_done {α : Type} (g : Window.World) (q : Query) (f : Answer→ α) :
    (play g (Plan.ask q fun z=>Plan.done (f z))).2=f (g q):=rfl
private theorem root_forget_some (v : Matched) (pick : Pick) (h : v.2=some pick) :
  root (Frozen.forget v)=(projectTop v.1 pick).roots:=by
 rcases v with ⟨rs,opt⟩
 dsimp only at h
 subst h
 rfl
private theorem play_generate_eq (sk : Secret) (g : Window.World) :
  (play g (Frozen.generate sk)).2 =
   pkOf (g (rootKey (root (Frozen.forget (play g (Frozen.retained (seedOf sk))).2)))):=by
 unfold Frozen.generate
 rw [Paid.play_link]
 exact play_ask_done g _ pkOf
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 A156.Flow.table A156.Frozen.signer A156.Frozen.retained A156.Frozen.projectTop
 A156.Port.reference A156.Yukon.oracle A156.Eager.tableDraw A156.Eager.extend
 A156.Shared.cells A156.Support.words A156.Support.allTables
 loggedGameJob
theorem shared_cells_subset_loggedDomain (seed : Key) (A : Key→ SignAdv) (Q : Nat) (k : Key)
  {q : Query} (hq : q ∈ Shared.cells Wire.pack (mkSecret seed k) verifier) :
  q ∈ loggedDomain seed A Q :=
 Support.part (n:=128) _ k (List.mem_append.mpr (.inl hq))
theorem loggedWorlds_balanced_shared (seed : Key) (z : Window.World) (A : Key→ SignAdv)
  (Q : Nat) (k : Key) :
  ∀ q ∈ Shared.cells Wire.pack (mkSecret seed k) verifier,
   Balanced (loggedWorlds seed z A Q) q :=
 fun _ hq=>Support.balanced z (shared_cells_subset_loggedDomain seed A Q k hq)
theorem supported_not_works (sk : Secret) (z : Window.World) :
   Eager.supported (Shared.cells Wire.pack sk verifier)
     (fun g => ¬ Shared.works Wire.pack sk verifier g):=by
 intro g h hagr
 have hreq : Support.restrict z (Shared.cells Wire.pack sk verifier) h =
     Support.restrict z (Shared.cells Wire.pack sk verifier) g:=by
   funext q
   unfold Support.restrict
   by_cases hq : q ∈ Shared.cells Wire.pack sk verifier
   · rw [if_pos hq,if_pos hq]
     exact hagr q hq
   · rw [if_neg hq,if_neg hq]
 have hw:=Shared.restrict_works Wire.pack sk verifier z h
 have hg:=Shared.restrict_works Wire.pack sk verifier z g
 rw [hreq] at hw
 exact not_congr (hw.symm.trans hg)
theorem loggedWorlds_not_works_le (seed : Key) (z : Window.World) (A : Key→ SignAdv)
   (Q : Nat) (k : Key) :
   let X:=loggedWorlds seed z A Q
   2 ^ 132 * mass X (fun g => ¬ Shared.works Wire.pack (mkSecret seed k) verifier g) ≤
     X.length:=by
 intro X
 let sk:=mkSecret seed k
 let S:=Shared.cells Wire.pack sk verifier
 let P : Window.World→ Prop:=fun g => ¬ Shared.works Wire.pack sk verifier g
 have hcross : (allTables z S).length * mass X P=X.length * mass (allTables z S) P :=
   Eager.cross X z S P (loggedWorlds_balanced_shared seed z A Q k) (supported_not_works sk z)
 have hstrong : 2 ^ 132 * mass (allTables z S) P ≤ (allTables z S).length :=
   Virtual.frozen_strong sk z
 have hpos : 0 < (allTables z S).length:=Support.not_empty z S
 apply Nat.le_of_mul_le_mul_left _ hpos
 calc (allTables z S).length * (2 ^ 132 * mass X P)
     = 2 ^ 132 * ((allTables z S).length * mass X P):=by
       rw [← Nat.mul_assoc,Nat.mul_comm (allTables z S).length (2 ^ 132),Nat.mul_assoc]
   _=2 ^ 132 * (X.length * mass (allTables z S) P):=by rw [hcross]
   _=X.length * (2 ^ 132 * mass (allTables z S) P):=by
       rw [← Nat.mul_assoc,Nat.mul_comm (2 ^ 132) X.length,Nat.mul_assoc]
   _ ≤ X.length * (allTables z S).length:=Nat.mul_le_mul_left X.length hstrong
   _=(allTables z S).length * X.length:=Nat.mul_comm _ _
private theorem nat_mul_wsum {α : Type} (c : Nat) (xs : List α) (f : α → Nat) :
    c * wsum xs f=wsum xs (fun x=>c * f x):=by
  induction xs with
  | nil=>simp [wsum]
  | cons x xs ih =>
    change c * (f x + wsum xs f)=c * f x + wsum xs (fun y=>c * f y)
    rw [Nat.mul_add,ih]
private theorem wsum_le_const {α : Type} (xs : List α) (f : α → Nat) (B : Nat)
    (h : ∀ x ∈ xs,f x ≤ B) :
    wsum xs f ≤ xs.length * B:=by
  induction xs with
  | nil=>simp [wsum]
  | cons x xs ih =>
    change f x + wsum xs f ≤ (xs.length + 1) * B
    have hx:=h x List.mem_cons_self
    have hxs:=ih (fun y hy=>h y (List.mem_cons_of_mem x hy))
    rw [Nat.add_mul,Nat.one_mul]
    omega
theorem worlds_not_works_le (z : Window.World) (Q : Nat) (A : Key→ SignAdv) (seed : Key) :
  let W:=HiddenSeed.worlds z Q A seed
  2 ^ 132 * mass W (fun gk => ¬ Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1) ≤
   W.length:=by
 intro W
 let X:=loggedWorlds seed z A Q
 let K:=Support.words 128
 change 2 ^ 132 * mass (prodList X K)
   (fun gk => ¬ Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1) ≤
   (prodList X K).length
 rw [mass_prodList_swap,nat_mul_wsum,prodList_length,Nat.mul_comm X.length K.length]
 exact wsum_le_const K _ X.length (fun k _=>loggedWorlds_not_works_le seed z A Q k)
private theorem pair_eq_of_snd {α β : Type} (v : α × β) {b : β} (h : v.2=b) :
    v=(v.1,b):=by
  cases v; dsimp only at h; subst h; rfl
private theorem works_retained_some (sk : Secret) (g : Window.World)
  (hw : Shared.works Wire.pack sk verifier g) :
  ∃ pick,(play g (Frozen.retained (seedOf sk))).2.2=some pick:=by
 cases hopt : (play g (Frozen.retained (seedOf sk))).2.2 with
 | none =>
  exfalso
  obtain ⟨sig,hsig,_⟩:=hw default
  have hmiss:=Frozen.top_miss Wire.pack sk g default hopt
  have hnone : (play g (Frozen.signFull Wire.pack sk default)).2=none :=
   congrArg Prod.snd hmiss
  rw [hnone] at hsig
  cases hsig
 | some pick=>exact ⟨pick,rfl⟩
private theorem works_not_topError (sk : Secret) (g : Window.World) (pick : Pick)
  (hpick : (play g (Frozen.retained (seedOf sk))).2.2=some pick) :
  ¬ Shared.topError Wire.pack sk g:=by
 intro htop
 have hteq : (play g (table (Shared.control Wire.pack) (seedOf sk))).2.2 =
   (Frozen.forget (play g (Frozen.retained (seedOf sk))).2).2 :=
  congrArg (fun p=>p.2.2) (Frozen.table_eq (Frozen.renderWith Wire.pack default) g (seedOf sk))
 have hnone : (play g (table (Shared.control Wire.pack) (seedOf sk))).2.2=none:=htop
 rw [hteq] at hnone
 unfold Frozen.forget at hnone
 simp only [hpick,Option.map_some] at hnone
 cases hnone
private theorem works_generate_nondefault (sk : Secret) (g : Window.World) (pick : Pick)
  (hpick : (play g (Frozen.retained (seedOf sk))).2.2=some pick) :
  (play g (Frozen.generate sk)).2 =
   pkOf (g (rootKey (projectTop (play g (Frozen.retained (seedOf sk))).2.1 pick).roots)) :=
 (play_generate_eq sk g).trans
  (congrArg (fun p=>pkOf (g (rootKey p))) (root_forget_some _ pick hpick))
theorem works_eliminates_all_failures (sk : Secret) (g : Window.World)
  (hw : Shared.works Wire.pack sk verifier g) :
  (∃ pick,(play g (Frozen.retained (seedOf sk))).2.2=some pick) ∧
  ¬ Shared.topError Wire.pack sk g ∧
  (∃ rs pick,(play g (Frozen.retained (seedOf sk))).2=(rs,some pick) ∧
   (play g (Frozen.generate sk)).2=pkOf (g (rootKey (projectTop rs pick).roots))) ∧
  (∀ m,∃ sig,
   (play g (Frozen.signFull Wire.pack sk m)).2=some sig ∧
   (play g (verify verifier (play g (Frozen.generate sk)).2 m sig)).2=true):=by
 obtain ⟨pick,hpick⟩:=works_retained_some sk g hw
 exact ⟨⟨pick,hpick⟩,
  works_not_topError sk g pick hpick,
  ⟨(play g (Frozen.retained (seedOf sk))).2.1,pick,
   pair_eq_of_snd _ hpick,
   works_generate_nondefault sk g pick hpick⟩,
  hw⟩
theorem per_seed_not_works_prob_le (z : Window.World) (Q : Nat) (A : Key→ SignAdv) (seed : Key) :
  let W:=HiddenSeed.worlds z Q A seed
  (mass W (fun gk => ¬ Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1) : ℝ≥0∞) /
    (W.length : ℝ≥0∞) ≤
   (1 : ℝ≥0∞) / (2 ^ 132 : ℝ≥0∞):=by
 intro W
 have hWpos : 0 < W.length:=HiddenSeed.positive z Q A seed
 have hWne : (W.length : ℝ≥0∞) ≠ 0:=Nat.cast_ne_zero.mpr hWpos.ne'
 have hWfin : (W.length : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
 have h2ne : (2 ^ 132 : ℝ≥0∞) ≠ 0:=by positivity
 have h2fin : (2 ^ 132 : ℝ≥0∞) ≠ ⊤ := by finiteness
 rw [ENNReal.div_le_iff hWne hWfin,one_div,mul_comm,
   ← div_eq_mul_inv,ENNReal.le_div_iff_mul_le (Or.inl h2ne) (Or.inl h2fin),mul_comm]
 have hnat:=worlds_not_works_le z Q A seed
 have hcast : ((2 ^ 132 * mass W (fun gk =>
   ¬ Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1) : Nat) : ℝ≥0∞) ≤
   (W.length : ℝ≥0∞):=Nat.cast_le.mpr hnat
 simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hcast
def goodWin (z : Window.World) (Q : Nat) (A : Key→ SignAdv) : ℝ≥0∞ :=
 (((2 ^ 128 : Nat) : ℝ≥0∞))⁻¹ * ∑ seed : Key,
  let W:=HiddenSeed.worlds z Q A seed
  (mass W (fun gk=>LoggedWinInBudget seed A Q gk ∧
    Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1) : ℝ≥0∞) /
   (W.length : ℝ≥0∞)
theorem win_le_goodWin_add (z : Window.World) (Q : Nat) (A : Key→ SignAdv) :
   HiddenSeed.win z Q A ≤ goodWin z Q A + (1 : ℝ≥0∞) / (2 ^ 132 : ℝ≥0∞):=by
 unfold HiddenSeed.win goodWin
 have hseed : ∀ seed : Key,
     let W:=HiddenSeed.worlds z Q A seed
     (mass W (LoggedWinInBudget seed A Q) : ℝ≥0∞) / (W.length : ℝ≥0∞) ≤
       (mass W (fun gk=>LoggedWinInBudget seed A Q gk ∧
           Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1) : ℝ≥0∞) /
         (W.length : ℝ≥0∞) + (1 : ℝ≥0∞) / (2 ^ 132 : ℝ≥0∞):=by
   intro seed W
   have hsplit : mass W (LoggedWinInBudget seed A Q) ≤
       mass W (fun gk=>LoggedWinInBudget seed A Q gk ∧
         Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1) +
       mass W (fun gk => ¬ Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1):=by
     have hu:=A156.Counts.union (xs:=W)
       (fun gk=>LoggedWinInBudget seed A Q gk ∧
         Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1)
       (fun gk => ¬ Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1)
     refine Nat.le_trans ?_ hu
     apply List.countP_mono_left
     intro gk _ hwin
     simp only [decide_eq_true_eq] at hwin ⊢
     by_cases hw : Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1
     · exact .inl ⟨hwin,hw⟩
     · exact .inr hw
   have hcast : (mass W (LoggedWinInBudget seed A Q) : ℝ≥0∞) ≤
       (mass W (fun gk=>LoggedWinInBudget seed A Q gk ∧
         Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1) : ℝ≥0∞) +
       (mass W (fun gk => ¬ Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1) : ℝ≥0∞):=by
     simpa only [Nat.cast_add] using (Nat.cast_le (α := ℝ≥0∞)).mpr hsplit
   calc (mass W (LoggedWinInBudget seed A Q) : ℝ≥0∞) / (W.length : ℝ≥0∞)
       ≤ ((mass W (fun gk=>LoggedWinInBudget seed A Q gk ∧
           Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1) : ℝ≥0∞) +
         (mass W (fun gk => ¬ Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1) : ℝ≥0∞)) /
         (W.length : ℝ≥0∞):=ENNReal.div_le_div_right hcast _
     _=(mass W (fun gk=>LoggedWinInBudget seed A Q gk ∧
           Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1) : ℝ≥0∞) / (W.length : ℝ≥0∞) +
         (mass W (fun gk => ¬ Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1) : ℝ≥0∞) /
           (W.length : ℝ≥0∞):=ENNReal.add_div
     _ ≤ _:=add_le_add (le_refl _) (per_seed_not_works_prob_le z Q A seed)
 have hsum:=Finset.sum_le_sum (s:=(Finset.univ : Finset Key)) (fun seed _=>hseed seed)
 rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ] at hsum
 have hcard : Fintype.card Key=2 ^ 128:=by simp [Key]
 rw [hcard,nsmul_eq_mul] at hsum
 calc (((2 ^ 128 : Nat) : ℝ≥0∞))⁻¹ * ∑ seed : Key,
       (mass (HiddenSeed.worlds z Q A seed) (LoggedWinInBudget seed A Q) : ℝ≥0∞) /
         ((HiddenSeed.worlds z Q A seed).length : ℝ≥0∞)
     ≤ (((2 ^ 128 : Nat) : ℝ≥0∞))⁻¹ *
       ((∑ seed : Key,
           (mass (HiddenSeed.worlds z Q A seed) (fun gk=>LoggedWinInBudget seed A Q gk ∧
               Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1) : ℝ≥0∞) /
             ((HiddenSeed.worlds z Q A seed).length : ℝ≥0∞)) +
         ((2 ^ 128 : Nat) : ℝ≥0∞) * ((1 : ℝ≥0∞) / (2 ^ 132 : ℝ≥0∞))) :=
       mul_le_mul_of_nonneg_left hsum zero_le
   _=(((2 ^ 128 : Nat) : ℝ≥0∞))⁻¹ *
         (∑ seed : Key,
           (mass (HiddenSeed.worlds z Q A seed) (fun gk=>LoggedWinInBudget seed A Q gk ∧
               Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1) : ℝ≥0∞) /
             ((HiddenSeed.worlds z Q A seed).length : ℝ≥0∞)) +
       ((((2 ^ 128 : Nat) : ℝ≥0∞))⁻¹ * ((2 ^ 128 : Nat) : ℝ≥0∞)) *
         ((1 : ℝ≥0∞) / (2 ^ 132 : ℝ≥0∞)):=by rw [mul_add,mul_assoc]
   _=_:=by
       have hnz : ((2 ^ 128 : Nat) : ℝ≥0∞) ≠ 0:=by positivity
       have hfin : ((2 ^ 128 : Nat) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
       rw [ENNReal.inv_mul_cancel hnz hfin,one_mul]
end A156.HiddenSeed.Reliability
end
end
