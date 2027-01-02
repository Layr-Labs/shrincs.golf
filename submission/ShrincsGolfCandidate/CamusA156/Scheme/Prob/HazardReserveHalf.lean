-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.HazardMissedVerify
import ShrincsGolfCandidate.CamusA156.Scheme.Security.EarlyFalling
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.DetachedPrices
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 950000
set_option maxRecDepth 7100
section
noncomputable section
namespace A156.Hazard
open A156.Flow A156.Window A156.Trace A156.Sampling A156.Frequency A156.Support
open A156.Early.KeyHiding A156.Early.Weighted A156.Early.StoppedPrefix A156.Early.LoggedForgery
open A156.Guess A156.PublicAuth A156.Detach A156.Paid A156.R97Proj
open A156.R97Bridge
open scoped Classical
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 A156.Frozen.retained
theorem forgetVerification {M S : Type} (f : M→ Option S) (accept : M→ S→ Prop)
    (complete : ∀ m v,f m=some v→ accept m v) :
    (∀ m,∃ v,f m=some v∧accept m v) ↔ ∀ m,∃ v,f m=some v:=by
  constructor
  · intro ok m
    obtain ⟨v,h,_⟩:=ok m
    exact ⟨v,h⟩
  · intro ok m
    obtain ⟨v,h⟩:=ok m
    exact ⟨v,h,complete m v h⟩
theorem honest (seed : Key) (x : PairWorld) (m : Message) (v : Signature) :
  (play (patchPrfRow 0#128 x.1 x.2)
   (Frozen.signFull Frozen.Wire.pack (mkSecret seed 0#128) m)).2=some v→
  (play x.1 (verify Frozen.verifier
   (play x.1 (Frozen.generate (mkSecret seed 0#128))).2 m v)).2=true:=by
 have H:=signWorld_honest_verify seed x m v
 simp only [signWorld,sk0] at H
 exact H
theorem works_raw (seed : Key) (x : PairWorld) :
  worksAt seed x ↔ ∀ m,∃ sig,(play (patchPrfRow 0#128 x.1 x.2)
  (Frozen.signFull Frozen.Wire.pack (mkSecret seed 0#128) m)).2=some sig:=by
 rw [worksAt]
 exact
 forgetVerification (fun m=>(play (patchPrfRow 0#128 x.1 x.2)
  (Frozen.signFull Frozen.Wire.pack (mkSecret seed 0#128) m)).2)
  (fun m v=>(play x.1 (verify Frozen.verifier
   (play x.1 (Frozen.generate (mkSecret seed 0#128))).2 m v)).2=true)
  (honest seed x)
end A156.Hazard
end
end
section
noncomputable section
namespace A156.Hazard
open A156.Flow A156.Window A156.Trace A156.Sampling A156.Frequency A156.Support
open A156.Early.KeyHiding A156.Early.Weighted A156.Early.StoppedPrefix A156.Early.LoggedForgery
open A156.Guess A156.PublicAuth A156.Detach A156.Paid A156.R97Proj
open A156.R97Bridge
open scoped Classical
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 A156.Frozen.retained
def sameAnswer (seed : Key) (x y : PairWorld) :=
 ∀ m : Message,(play (patchPrfRow 0#128 y.1 y.2)
   (Frozen.signFull Frozen.Wire.pack (mkSecret seed 0#128) m)).2 =
  (play (patchPrfRow 0#128 x.1 x.2)
   (Frozen.signFull Frozen.Wire.pack (mkSecret seed 0#128) m)).2
theorem same_works (seed : Key) (x y : PairWorld)
  (sign : sameAnswer seed x y) :
  worksAt seed y ↔ worksAt seed x:=by
 rw [works_raw,works_raw]
 exact forall_congr' fun m => Iff.of_eq
  (congrArg (fun s : Option Signature => ∃ v,s=some v) (sign m))
end A156.Hazard
end
end
section
noncomputable section
namespace A156.Hazard
open A156.Flow A156.Window A156.Trace A156.Sampling A156.Frequency A156.Support
open A156.Early.KeyHiding A156.Early.Weighted A156.Early.StoppedPrefix A156.Early.LoggedForgery
open A156.Guess A156.PublicAuth A156.Detach A156.Paid A156.R97Proj
open A156.R97Bridge
open scoped Classical
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 A156.Frozen.retained
def canonical (seed : Key) (g : World) : Query :=
 rootKey (root (Frozen.forget (play g (Frozen.retained seed)).2))
theorem key_raw (sk : Secret) (g : World) :
  (play g (Frozen.generate sk)).2 =
  pkOf (g (rootKey (root (Frozen.forget (play g (Frozen.retained (seedOf sk))).2)))):=by
 rw [Frozen.generate,play_link]
 simp only [play]
theorem key_value (seed : Key) (g : World) :
  (play g (Frozen.generate (mkSecret seed 0#128))).2=pkOf (g (canonical seed g)) :=
 (key_raw _ _).trans (congrArg (fun k=>pkOf (g (canonical k g)))
  (seedOf_mkSecret seed 0#128))
theorem root_inert (seed : Key) (i : Pair) {g h : World}
    (off : ∀ a,a ≠ rootKey i→ g a=h a) :
    canonical seed g=canonical seed h:=by
  have same:=(play_eq_iff (Frozen.retained seed) h g).2
    (fun a m=>off a (table_root seed h a m i))
  rw [canonical,canonical,same]
theorem signer_inert (seed : Key) (u : World) (i : Pair) {g h : World}
    (off : ∀ a,a ≠ rootKey i→ g a=h a) :
    sameAnswer seed (h,u) (g,u):=by
  intro m
  let p:=Frozen.signFull Frozen.Wire.pack (mkSecret seed 0#128) m
  have eq:=play_eq_iff p (patchPrfRow 0#128 h u) (patchPrfRow 0#128 g u)
  apply congrArg Prod.snd
  apply eq.mpr
  intro a mem
  have ne:=sign_root Frozen.Wire.pack (mkSecret seed 0#128) m
    (patchPrfRow 0#128 h u) a mem i
  simp only [patchPrfRow,off a ne]
theorem root_ord (i : Pair) : ordinaryKey (rootKey i) :=
 ⟨core_away (root_core i),core_noPrf (root_core i)⟩
end A156.Hazard
end
end
section
noncomputable section
namespace A156.Hazard
open A156.Flow A156.Window A156.Trace A156.Sampling A156.Frequency A156.Support
open A156.Early.KeyHiding A156.Early.Weighted A156.Early.StoppedPrefix A156.Early.LoggedForgery
open A156.Guess A156.PublicAuth A156.Detach A156.Paid A156.R97Proj
open A156.R97Bridge
open scoped Classical
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 A156.Frozen.retained
theorem general_order {q : Query} (ok : ordinaryKey q)
    {g h : World} (off : ∀ a,a ≠ q→ g a=h a)
    (s t : Message→ Option Signature) (A : Key→ SignAdv) (p k : Key) (Q u : Nat)
    (sign : ∀ m,t m=s m) (key : p=k)
    (miss : q ∉ paidQueries (events h s (A k) Q u)) :
    events g t (A p) Q u=events h s (A k) Q u:=by
  rw [funext sign,key]
  exact missed_events ok off _ _ _ _ miss
theorem missed_ordered {q : Query} (ok : ordinaryKey q)
    {seed : Key} {x y : PairWorld} (A : Key→ SignAdv) (Q : Nat)
    (off : ∀ a,a ≠ q→ y.1 a=x.1 a)
    (key : (play y.1 (Frozen.generate (mkSecret seed 0#128))).2=(play x.1 (Frozen.generate (mkSecret seed 0#128))).2)
    (sign : sameAnswer seed x y)
    (miss : q ∉ paidQueries (ordered seed x A Q)) :
    ordered seed y A Q=ordered seed x A Q:=by
  rw [ordered,ordered]
  rw [ordered] at miss
  exact general_order ok off _ _ A _ _ Q _ sign key miss
def tape (seed : Key) (A : Key→ SignAdv) (Q : Nat) (x : PairWorld) :=
 let out:=ordered seed x A Q
 paidQueries out ++ verifyQueries (play x.1 (Frozen.generate (mkSecret seed 0#128))).2 x.1 out.1
theorem missed_tape {q : Query} (ok : ordinaryKey q)
    {seed : Key} {x y : PairWorld} (A : Key→ SignAdv) (Q : Nat)
    (off : ∀ a,a ≠ q→ y.1 a=x.1 a)
    (key : (play y.1 (Frozen.generate (mkSecret seed 0#128))).2=(play x.1 (Frozen.generate (mkSecret seed 0#128))).2)
    (sign : sameAnswer seed x y)
    (miss : q ∉ tape seed A Q x) :
    tape seed A Q y=tape seed A Q x:=by
  rw [tape] at miss
  obtain ⟨md,mv⟩:=not_or.mp (mt List.mem_append.mpr miss)
  have eq:=missed_ordered (seed:=seed) (x:=x) (y:=y) ok A Q off key sign md
  have ev:=missed_verify off ((play x.1 (Frozen.generate (mkSecret seed 0#128))).2) (ordered seed x A Q).1 mv
  rw [tape,tape]
  exact congrArg₂ List.append (congrArg paidQueries eq)
    ((congrArg₂ (fun (k : Key) (ans : Answered)=>verifyQueries k y.1 ans.1) key eq).trans ev)
theorem tape_mem_iff {q : Query} (ok : ordinaryKey q)
    {seed : Key} {x y : PairWorld} (A : Key→ SignAdv) (Q : Nat)
    (off : ∀ a,a ≠ q→ y.1 a=x.1 a)
    (key : (play y.1 (Frozen.generate (mkSecret seed 0#128))).2=(play x.1 (Frozen.generate (mkSecret seed 0#128))).2)
    (sign : sameAnswer seed x y) :
    q ∈ tape seed A Q y ↔ q ∈ tape seed A Q x:=by
  constructor
  · intro m
    by_contra h
    exact h ((missed_tape ok A Q off key sign h) ▸ m)
  · intro m
    by_contra h
    have eq:=missed_tape (x:=y) (y:=x) ok A Q (fun a d=>(off a d).symm) key.symm (fun m=>(sign m).symm) h
    exact h (eq ▸ m)
end A156.Hazard
end
end
section
noncomputable section
namespace A156.Hazard
open A156.Flow A156.Window A156.Trace A156.Sampling A156.Frequency A156.Support
open A156.Early.KeyHiding A156.Early.Weighted A156.Early.StoppedPrefix A156.Early.LoggedForgery
open A156.Guess A156.PublicAuth A156.Detach A156.Paid A156.R97Proj
open A156.R97Bridge
open scoped Classical
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 A156.Frozen.retained
def rootMarker (seed : Key) (u : World) (A : Key→ SignAdv) (Q : Nat)
  (q : Query) (g : World) : Option Key :=
 if q=canonical seed g then none
 else if worksAt seed (g,u)∧q ∈ tape seed A Q (g,u) then
  some (pkOf (g (canonical seed g))) else none
theorem rootMarker_inert (seed : Key) (u : World) (A : Key→ SignAdv) (Q : Nat)
   (i : Pair) : InvarAt (rootKey i) (rootMarker seed u A Q (rootKey i)):=by
 intro g v
 let q:=rootKey i
 let h:=put g q v
 have off : ∀ a,a ≠ q→ h a=g a:=fun _ ne=>if_neg ne
 have same:=root_inert seed i off
 by_cases own : q=canonical seed g
 · have own' := own.trans same.symm
   exact (if_pos own' : rootMarker seed u A Q q h = none).trans
     (if_pos own : rootMarker seed u A Q q g=none).symm
 have val : h (canonical seed h)=g (canonical seed g) :=
   (congrArg h same).trans (off _ (Ne.symm own))
 have pub:=(key_value seed h).trans ((congrArg pkOf val).trans (key_value seed g).symm)
 have sign:=signer_inert seed u i off
 have works:=same_works seed (g,u) (h,u) sign
 have viewed' := tape_mem_iff (x:=(g,u)) (y:=(h,u)) (seed:=seed)
   (root_ord i) A Q off pub sign
 have own' : q ≠ canonical seed h := fun e => own (e.trans same)
 change rootMarker seed u A Q q h=rootMarker seed u A Q q g
 unfold rootMarker
 rw [if_neg own',if_neg own]
 exact if_ctx_congr (and_congr works viewed') (fun _=>congrArg some (congrArg pkOf val))
   (fun _=>rfl)
theorem root_in_log (seed : Key) (A : Key→ SignAdv) (Q : Nat) (i : Pair) :
  rootKey i ∈ loggedDomain seed A Q :=
 one_block_in_stoppedDomain seed (embedGameAdv A) Q (rootKey i).2
theorem root_price_one (seed : Key) (z u : World) (A : Key→ SignAdv) (Q : Nat)
  (q : Query) (isRoot : ∃ i,q=rootKey i) :
  2^128 * wsum (loggedWorlds seed z A Q)
   (fun g=>if rootMarker seed u A Q q g=some (pkOf (g q)) then 1 else 0) =
  wsum (loggedWorlds seed z A Q)
   (fun g=>if (rootMarker seed u A Q q g).isSome then 1 else 0):=by
 obtain ⟨i,rfl⟩:=isRoot
 exact wsum_uniform_target pkExtract (A156.Support.balanced z (root_in_log seed A Q i))
  (invarAt_const _ 1) (rootMarker_inert seed u A Q i)
end A156.Hazard
end
end
section
noncomputable section
namespace A156.Hazard
open A156.Flow A156.Window A156.Trace A156.Sampling A156.Frequency A156.Support
open A156.Early.KeyHiding A156.Early.Weighted A156.Early.StoppedPrefix A156.Early.LoggedForgery
open A156.Guess A156.PublicAuth A156.Detach A156.Paid A156.R97Proj
open A156.R97Bridge
open scoped Classical
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 A156.Frozen.retained
open A156.Frozen
def isRoot (q : Query) := ∃ i,q=rootKey i
def rootDomain (seed : Key) (A : Key→ SignAdv) (Q : Nat) : List Query :=
 (dedup (loggedDomain seed A Q)).filter (fun q=>decide (isRoot q))
theorem rootDomain_mem (seed : Key) (A : Key→ SignAdv) (Q : Nat) (q : Query) :
  q ∈ rootDomain seed A Q ↔ isRoot q:=by
 unfold rootDomain
 rw [List.mem_filter,mem_dedup,decide_eq_true_iff]
 refine ⟨fun t=>t.2,fun t=>⟨?_,t⟩⟩
 obtain ⟨i,rfl⟩:=t
 exact root_in_log seed A Q i
theorem rootDomain_nd (seed : Key) (A : Key→ SignAdv) (Q : Nat) :
  (rootDomain seed A Q).Nodup :=
 (nodup_dedup _).sublist List.filter_sublist
def touch (seed : Key) (A : Key→ SignAdv) (Q : Nat) (q : Query) (x : PairWorld) :=
 (rootMarker seed x.2 A Q q x.1).isSome=true
def contact (seed : Key) (A : Key→ SignAdv) (Q : Nat) (q : Query) (x : PairWorld) :=
 rootMarker seed x.2 A Q q x.1=some (pkOf (x.1 q))
theorem by_decision (P : Prop) (a b : Decidable P) :
  @ite Nat P a 1 0 = @ite Nat P b 1 0 :=
 congrArg (fun d : Decidable P => @ite Nat P d 1 0) (Subsingleton.elim a b)
theorem root_trial_pair_price (seed : Key) (z : World) (A : Key→ SignAdv) (Q : Nat)
   (q : Query) (atRoot : isRoot q) :
   2^128 * mass (publicWorlds seed z A Q) (contact seed A Q q) =
     mass (publicWorlds seed z A Q) (touch seed A Q q):=by
 rw [← wsum_ind_eq_mass,← wsum_ind_eq_mass,publicWorlds,wsum_prodList_swap,
   wsum_prodList_swap,← wsum_mul_left]
 apply wsum_congr
 intro u _
 refine Eq.trans ?_ ((root_price_one seed z u A Q q atRoot).trans ?_)
 · apply congrArg (fun v : Nat=>2^128*v)
   apply wsum_congr
   intro g _
   exact by_decision _ _ _
 · apply wsum_congr
   intro g _
   exact by_decision _ _ _
def queriedRoots (seed : Key) (A : Key→ SignAdv) (Q : Nat) (x : PairWorld) :=
 marked (rootDomain seed A Q) (touch seed A Q) x
def rootLoss (seed : Key) (A : Key→ SignAdv) (Q : Nat) (x : PairWorld) : Prop :=
 worksAt seed x ∧ ∃ (m : Message) (sig : Signature) (salt : Salt) (final : Pair),
  (ordered seed x A Q).1=some (m,sig) ∧
  rootKey final ∈ publicCheckQs x.1 seed (salt,m) sig ∧
  rootKey final ≠ canonical seed x.1 ∧
  pkOf (x.1 (rootKey final))=pkOf (x.1 (canonical seed x.1))
theorem submitted_in_tape (seed : Key) (A : Key→ SignAdv) (Q : Nat) (x : PairWorld)
  (m : Message) (sig : Signature) (salt : Salt)
  (out : (ordered seed x A Q).1=some (m,sig))
  (q : Query) (mem : q ∈ publicCheckQs x.1 seed (salt,m) sig) :
  q ∈ tape seed A Q x:=by
 apply List.mem_append.mpr
 right
 rw [out,verifyQueries]
 exact mem
theorem cover_root (seed : Key) (A : Key→ SignAdv) (Q : Nat) (x : PairWorld)
  (hit : rootLoss seed A Q x) :
  ∃ q ∈ rootDomain seed A Q,contact seed A Q q x:=by
 obtain ⟨hw,m,sig,salt,i,out,mem,ne,eq⟩:=hit
 have ptr:=submitted_in_tape seed A Q x m sig salt out _ mem
 refine ⟨rootKey i,(rootDomain_mem ..).mpr ⟨i,rfl⟩,?_⟩
 unfold contact rootMarker
 rw [if_neg ne,if_pos (show worksAt seed (x.1,x.2)∧_ from ⟨hw,ptr⟩),eq]
theorem bill_roots (seed : Key) (z : World) (A : Key→ SignAdv) (Q : Nat) :
  2^128 * mass (publicWorlds seed z A Q) (rootLoss seed A Q) ≤
   wsum (publicWorlds seed z A Q) (fun x=>(queriedRoots seed A Q x).length) :=
 marked_bill _ (rootDomain seed A Q) _ (contact seed A Q) (touch seed A Q)
  (fun q mem=>root_trial_pair_price seed z A Q q ((rootDomain_mem ..).mp mem)) _
  (fun x _ h=>cover_root seed A Q x h)
end A156.Hazard
end
end
section
noncomputable section
namespace A156.Hazard
open A156.Flow A156.Window A156.Trace A156.Sampling A156.Frequency A156.Support
open A156.Early.KeyHiding A156.Early.Weighted A156.Early.StoppedPrefix A156.Early.LoggedForgery
open A156.Guess A156.PublicAuth A156.Detach A156.Paid A156.R97Proj
open A156.R97Bridge
open scoped Classical
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 A156.Frozen.retained
open A156.Frozen
theorem touch_iff (seed : Key) (A : Key→ SignAdv) (Q : Nat) (q : Query) (x : PairWorld) :
   touch seed A Q q x ↔
   q ≠ canonical seed x.1∧worksAt seed x∧q ∈ tape seed A Q x:=by
 unfold touch rootMarker
 split
 · rename_i eq
   exact ⟨fun h=>(by cases h),fun h=>False.elim (h.1 eq)⟩
 · rename_i ne
   split
   · rename_i ok
     exact ⟨fun _=>⟨ne,ok⟩,fun _=>rfl⟩
   · rename_i bad
     exact ⟨fun h=>(by cases h),fun h=>False.elim (bad h.2)⟩
theorem verify_length (pk : Key) (g : World) (answer : Option (Message × Signature)) :
  (verifyQueries pk g answer).length ≤ 2247:=by
 cases answer with
 | none=>exact Nat.zero_le _
 | some z =>
  rw [verifyQueries,Auth.requests,List.length_map]
  exact Nat.le_trans (Frozen.verify_cost g pk z.1 z.2).1 (by decide)
theorem tape_budget (seed : Key) (A : Key→ SignAdv) (Q : Nat) (x : PairWorld) :
  (tape seed A Q x).length ≤ ordinary seed A Q (a156SignCap Q) x + 2247:=by
 have cnt:=(census_ordered seed x A Q).charged
 rw [tape]
 simp only [List.length_append,paidQueries,List.length_map,cnt]
 exact Nat.add_le_add_left (verify_length ..) _
def family (P : Query→ Prop) (qs : List Query):=qs.filter (fun q=>decide (P q))
theorem charge_roots (seed : Key) (A : Key→ SignAdv) (Q : Nat) (x : PairWorld) :
   (queriedRoots seed A Q x).length ≤
     if worksAt seed x then (family isRoot (tape seed A Q x)).length else 0:=by
 by_cases hw : worksAt seed x
 · rw [if_pos hw]
   apply marked_cap _ _ _ (rootDomain_nd ..)
   intro q m eq
   exact List.mem_filter.mpr ⟨((touch_iff ..).mp eq).2.2,
     decide_eq_true ((rootDomain_mem ..).mp m)⟩
 · rw [if_neg hw]
   apply marked_cap _ _ _ (rootDomain_nd ..) []
   intro q _ eq
   exact False.elim (hw ((touch_iff ..).mp eq).2.1)
end A156.Hazard
end
end
section
noncomputable section
namespace A156.Hazard
open A156.Flow A156.Window A156.Trace A156.Sampling A156.Frequency A156.Support
open A156.Early.KeyHiding A156.Early.Weighted A156.Early.StoppedPrefix A156.Early.LoggedForgery
open A156.Guess A156.PublicAuth A156.Detach A156.Paid A156.R97Proj
open A156.R97Bridge
open scoped Classical
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 A156.Frozen.retained
open OracleComp OracleSpec OracleComp.EvalDist
open A156.DetachedPrices
open scoped ENNReal BigOperators
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
theorem charge_table {X : Type} (xs : List X) (pos : 0 < xs.length)
    (P : X→ Prop) (u : X→ Nat)
    (bound : 2^128 * mass xs P ≤ wsum xs u) :
    expectedValue (draw xs pos) (fun x=>rInd (P x)) ≤
      expectedValue (draw xs pos) (fun x=>(u x : ℝ≥0∞) / ((2^128 : Nat) : ℝ≥0∞)):=by
  rw [avg_fiber,draw_ev,sum_count,mul_comm,← div_eq_mul_inv]
  apply fraction pos (Nat.mul_pos pos (by decide))
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right xs.length bound)
  ac_rfl
theorem charge_trial (z : World) (A : Key→ SignAdv) (Q : Nat)
  (loss : Key→ PairWorld→ Prop) (used : Key→ PairWorld→ Nat)
  (charge : ∀ seed,
   2^128 * mass (publicWorlds seed z A Q) (loss seed) ≤
       wsum (publicWorlds seed z A Q) (used seed)) :
  expectedValue (trial z A Q) (fun x=>rInd (loss x.1 x.2)) ≤
  expectedValue (trial z A Q) (fun x=>(used x.1 x.2 : ℝ≥0∞) / ((2^128 : Nat) : ℝ≥0∞)):=by
 unfold trial
 rw [expectedValue_bind,expectedValue_bind]
 refine expectedValue_mono _ (fun seed => ?_)
 rw [expectedValue_bind,expectedValue_bind]
 simp only [expectedValue_pure]
 exact charge_table _ (Guess.positive ..) _ _ (charge seed)
def rootSlots (A : Key→ SignAdv) (Q : Nat) (sx : Trial) : Nat :=
 if worksAt sx.1 sx.2 then (family isRoot (tape sx.1 A Q sx.2)).length else 0
theorem trial_root_bound (z : World) (A : Key→ SignAdv) (Q : Nat) :
  expectedValue (trial z A Q) (fun sx=>rInd (rootLoss sx.1 A Q sx.2)) ≤
  expectedValue (trial z A Q) (fun sx=>a156Strike * (rootSlots A Q sx : ℝ≥0∞)):=by
 have hit:=charge_trial z A Q (fun seed=>rootLoss seed A Q)
  (fun seed x=>(queriedRoots seed A Q x).length) (fun seed=>bill_roots seed z A Q)
 apply le_trans hit
 refine expectedValue_mono _ (fun sx => ?_)
 rw [div_eq_mul_inv,mul_comm,Nat.cast_pow,Nat.cast_ofNat]
 exact mul_le_mul' Guess.key_price (Nat.cast_le.mpr (charge_roots sx.1 A Q sx.2))
end A156.Hazard
end
end
section
noncomputable section
namespace A156.Hazard
open A156.R97Bridge A156.DetachedPrices A156.Guess
open scoped ENNReal
theorem tiny_fee :
  (2247:ℚ) * A156.Frozen.strike ≤ (381615:ℚ) * A156.Frozen.hit:=by decide +kernel
theorem late_fee :
  (3371:ℚ) * A156.Frozen.strike ≤
   (8755824:ℚ) * (A156.Frozen.strike * A156.Frozen.foreignRoot):=by decide +kernel
theorem parts_positive :
  0 < A156.Frozen.strike∧0 < A156.Frozen.foreignHalf∧0 < A156.Frozen.foreignRoot :=
 by decide +kernel
end A156.Hazard
end
end
section
noncomputable section
namespace A156.Hazard
open A156.R97Bridge A156.DetachedPrices A156.Guess
open scoped ENNReal
open A156.Frozen
attribute [local irreducible] foreignHalf foreignRoot strike hit
theorem strike_q : a156StrikeQ=strike / (2:ℚ)^127:=by unfold strike; rfl
theorem charge_of_q (Q : Nat) (v : ℚ) :
  charge Q v=ofQ ((Q:ℚ)*v / (2:ℚ)^127):=by
 rw [mul_div_assoc,ofQ_mul (by positivity : (0:ℚ) ≤ (Q:ℚ)),ofQ_nat]
 rfl
theorem fee_units (Q n m : Nat) (v : ℚ) (hv : 0 ≤ v)
  (budget : m ≤ Q) (cost : (n:ℚ)*strike ≤ (m:ℚ)*v) :
  a156Strike * (n:ℝ≥0∞) ≤ charge Q v:=by
 have c:=cost.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr budget) hv)
 rw [mul_comm,a156Strike,strike_q,← ofQ_nat n,
  ← ofQ_mul (by positivity : (0:ℚ) ≤ (n:ℚ)),← mul_div_assoc,charge_of_q]
 exact ofQ_mono (div_le_div_of_nonneg_right c (by positivity))
def halfRate : ℚ := strike * (foreignHalf / 2)
def rootRate : ℚ := strike * foreignRoot
theorem rate_facts : 0 ≤ halfRate∧0 ≤ rootRate∧hit=halfRate + rootRate:=by
 obtain ⟨hs,hh,hr⟩:=parts_positive
 unfold halfRate rootRate
 refine ⟨by positivity,by positivity,?_⟩
 unfold hit
 exact (mul_add strike (foreignHalf/2) foreignRoot)
theorem fee_small {Q : Nat} (h : 381615 ≤ Q) :
    a156Strike * 2247 ≤ charge Q hit:=by
  obtain ⟨hh,hr,e⟩:=rate_facts
  have a := fee_units Q 2247 381615 hit (by rw [e]; exact add_nonneg hh hr)
    h (by simp only [Nat.cast_ofNat]; exact tiny_fee)
  simpa only [Nat.cast_ofNat] using a
theorem fee_large {Q : Nat} (h : 8755824 ≤ Q) :
    a156Strike * 3371 + charge Q halfRate ≤ charge Q hit:=by
  obtain ⟨hh,hr,e⟩:=rate_facts
  have a:=fee_units Q 3371 8755824 rootRate hr h
    (by simp only [Nat.cast_ofNat]; exact late_fee)
  rw [e,charge_add Q hh hr,add_comm]
  simp only [Nat.cast_ofNat] at a
  exact add_le_add_right a _
end A156.Hazard
end
end
section
noncomputable section
namespace A156.Hazard
open A156.Flow A156.Window A156.Trace A156.Sampling A156.Frequency A156.Support
open A156.Early.KeyHiding A156.Early.Weighted A156.Early.StoppedPrefix A156.Early.LoggedForgery
open A156.Guess A156.PublicAuth A156.Detach A156.Paid A156.R97Proj
open A156.R97Bridge
open scoped Classical
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 A156.Frozen.retained
open OracleComp OracleSpec OracleComp.EvalDist
open A156.DetachedPrices
open scoped ENNReal BigOperators
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
open A156.G2.Schedule
open A156.R97Prob
theorem trial_context (z : World) (A : Key→ SignAdv) (Q : Nat) (f : Base→ ℝ≥0∞) :
  expectedValue (trial z A Q) (fun sx=>f (sx.1,sx.2.1)) =
  expectedValue (context z Q A) f:=by
 unfold trial context
 simp only [expectedValue_bind,expectedValue_pure]
 congr 1
 funext seed
 unfold publicWorlds
 rw [expectedValue_draw_prodList _ _ (loggedWorlds_nonempty seed z A Q) (prfRowWorlds_nonempty z)]
 congr 1
 funext g
 exact ShrincsGolfCandidate.Bgs4.Ext2899.R97.ev_const (draw (prfRowWorlds z) (prfRowWorlds_nonempty z)) (f (seed,g))
def verifyExtra (Q : Nat) : ℝ≥0∞ :=
 if 8755824 ≤ Q then a156Strike*3371 else a156Strike*2247
def residualHalf (Q : Nat) : ℝ≥0∞ :=
 if 8755824 ≤ Q then charge Q halfRate else 0
theorem allowance (Q : Nat) (lo : 381615 ≤ Q) :
   verifyExtra Q + residualHalf Q ≤ charge Q Frozen.hit:=by
 by_cases h : 8755824 ≤ Q
 · simpa only [verifyExtra,residualHalf,if_pos h] using fee_large h
 · simpa only [verifyExtra,residualHalf,if_neg h,add_zero] using fee_small lo
def ifWorking (p : ℝ≥0∞) (sx : Trial):=if worksAt sx.1 sx.2 then p else 0
end A156.Hazard
end
end
section
noncomputable section
namespace A156.Hazard
open A156.Flow A156.Window A156.Trace A156.Sampling A156.Frequency A156.Support
open A156.Early.KeyHiding A156.Early.Weighted A156.Early.StoppedPrefix A156.Early.LoggedForgery
open A156.Guess A156.PublicAuth A156.Detach A156.Paid A156.R97Proj
open A156.R97Bridge
open scoped Classical
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 A156.Frozen.retained
open OracleComp OracleSpec OracleComp.EvalDist
open A156.DetachedPrices
open scoped ENNReal BigOperators
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
open A156.G2.Schedule A156.R97Prob
def canHalf (Q : Nat) : Prop:=1903440 ≤ Q
def reserveHalf (Q : Nat):=if canHalf Q then charge Q halfRate else 0
def reserveVerify (Q : Nat):=if canHalf Q then a156Strike * 3371 else a156Strike * 2247
end A156.Hazard
end
end

