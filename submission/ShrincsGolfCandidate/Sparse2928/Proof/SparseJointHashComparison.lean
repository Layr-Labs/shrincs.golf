import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointMoves
namespace ShrincsGolfCandidate.Sparse2928.JointCoupling
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3 V3.Requests V3.BlindCore V3.SparseBlindGame
open JointSecurity JointIdeal
open V3.SecPlanting (Words)
open scoped ENNReal
set_option maxRecDepth 7800
set_option maxHeartbeats 360000
variable {E : Finset Query}

theorem compare_coin {α : Type} (t : Tables E) (Q : Nat) (P : α→GameLog→Prop) (event : Outcome α→Prop)
    (q : unifSpec.Domain) (k : unifSpec.Range q→OracleComp Play α) (ih : ∀y,Comparison t Q P event (k y)) :
    Comparison t Q P event (Play.query (.inl (.inl q)) >>= k) := by
  intro memo d u s tr linked budget
  rw [exec_coin,eager]
  simp only [idealRun,construct_query_bind,idealAnswer,idealCost,Nat.add_zero,addLog,addTrace]
  rw [←probEvent_evalSPMF,evalSPMF_bind_bind_swap,probEvent_evalSPMF]
  rw [probEvent_bind_eq_expectedValue,probEvent_bind_eq_expectedValue]
  exact expectedValue_mono _ (fun y=>ih y memo d u s tr linked budget)

theorem compare_digest {α : Type} (t : Tables E) (Q : Nat) (P : α→GameLog→Prop) (event : Outcome α→Prop)
    (q : Query) (k : BitVec 256→OracleComp Play α) (ih : ∀y,Comparison t Q P event (k y))
    (memo : QueryCache HashSpec) (d : SparseAdvance.State) (u : Nat) (s : Running) (tr : List Query)
    (linked : Links t memo d s) (budget : Q≤u+s.credit.left) (room : s.credit.left≠0)
    (tag : _root_.Sparse2928.tag q=3) (inside : q∈E) :
    Pr[CutWin P Q | eager t memo (Play.query (.inl (.inr q)) >>= k) u s tr] ≤
    Pr[event | exec t (Play.query (.inl (.inr q)) >>= k) s d] := by
  let next (x : BitVec 256) (h : Hash) := idealRun h t.key (k x) (u+1) s.log (q::tr)
  change Pr[CutWin P Q | ($ᵗ Words E) >>= fun w=>next (t.complete memo w q) (t.complete memo w)] ≤ _
  rw [exec_digest t q k s d room tag]
  simp only [Tables.complete]
  rw [←probEvent_evalSPMF,open_digest t.key t.base E memo d linked.memo_agrees q tag inside next,probEvent_evalSPMF]
  rw [probEvent_bind_eq_expectedValue,probEvent_bind_eq_expectedValue]
  apply expectedValue_mono_of_support
  intro z hz
  have balance : Q≤(u+1)+(rawNext s q z.1).credit.left:=by simp only [rawNext,spend];omega
  exact ih z.1 (memo.cacheQuery q z.1) z.2 (u+1) (rawNext s q z.1) (q::tr)
    (links_digest t memo d s linked q tag z hz) balance

open private request_fixed from ShrincsGolfCandidate.Sparse2928.Proof.SparseBlindGame in
theorem compare_ordinary {α : Type} (t : Tables E) (Q : Nat) (P : α→GameLog→Prop) (event : Outcome α→Prop)
    (allBad : Includes t event) (q : Query) (k : BitVec 256→OracleComp Play α) (ih : ∀y,Comparison t Q P event (k y))
    (memo : QueryCache HashSpec) (d : SparseAdvance.State) (u : Nat) (s : Running) (tr : List Query)
    (linked : Links t memo d s) (budget : Q≤u+s.credit.left) (room : s.credit.left≠0)
    (off : _root_.Sparse2928.tag q≠3) :
    Pr[CutWin P Q | eager t memo (Play.query (.inl (.inr q)) >>= k) u s tr] ≤
    Pr[event | exec t (Play.query (.inl (.inr q)) >>= k) s d] := by
  obtain ⟨z,fixed⟩:=request_fixed JointSecurity.registered t.lo t.hi t.normal q s.shadow false
  change req t q s (s.shadow.seen,false)=pure z at fixed
  rw [exec_ordinary t q k s d room off,fixed,pure_bind]
  let next:=otherNext s q z.1.2
  have sticky (hit : Sticky.Hit t.key next (z.2,d,false)) :
      Pr[event | JointForward.run t.lo t.normal (play t.hi (k z.1.1) next) (z.2,d,false)] = 1 :=
    Sticky.one t.lo t.normal t.hi t.key _ next _ hit event allBad
  by_cases key:UpperSecurity.SecretHit t.key q
  · rw [sticky (Or.inl ⟨q,List.mem_cons_self ..,key⟩)];exact probEvent_le_one
  cases bad:z.2.2 with
  | true=>rw [sticky (Or.inr (Or.inl bad))];exact probEvent_le_one
  | false=>
    have hz : z∈support (req t q s (s.shadow.seen,false)):=by rw [fixed,mem_support_pure_iff]
    obtain ⟨links,record,answer⟩:=links_ordinary t memo d s linked q off key z hz bad
    have state : z.2=(next.shadow.seen,false):=Prod.ext record bad
    have h (w : Words E) : @Eq (BitVec 256) (t.complete memo w q) z.1.1:=(answer w).symm
    rw [state]
    simp only [eager,idealRun,construct_query_bind,idealAnswer,pure_bind,idealCost,addLog,addTrace,h]
    exact ih z.1.1 memo d (u+1) next (q::tr) links (by dsimp [next,otherNext,spend];omega)

theorem compare_hash {α : Type} (t : Tables E) (Q : Nat) (P : α→GameLog→Prop) (event : Outcome α→Prop)
    (allBad : Includes t event) (q : Query) (k : BitVec 256→OracleComp Play α) (ih : ∀y,Comparison t Q P event (k y))
    (inside : q∈E) : Comparison t Q P event (Play.query (.inl (.inr q)) >>= k) := by
  intro memo d u s tr linked budget
  by_cases empty:s.credit.left=0
  · have zero (w : Words E) : Pr[CutWin P Q | idealRun (t.complete memo w) t.key (k (t.complete memo w q)) (u+1)
        s.log (q::tr)] =0 := over_budget _ _ _ _ _ _ _ _ (by omega)
    change Pr[CutWin P Q | ($ᵗ Words E) >>= fun w=>idealRun (t.complete memo w) t.key
      (k (t.complete memo w q)) (u+1) s.log (q::tr)] ≤ _
    rw [probEvent_bind_eq_expectedValue]
    simp only [zero,SecCoverage.mean_const,zero_le]
  · by_cases tag:_root_.Sparse2928.tag q=3
    · exact compare_digest t Q P event q k ih memo d u s tr linked budget empty tag inside
    · exact compare_ordinary t Q P event allBad q k ih memo d u s tr linked budget empty tag
end ShrincsGolfCandidate.Sparse2928.JointCoupling
#print axioms ShrincsGolfCandidate.Sparse2928.JointCoupling.compare_hash
#print axioms ShrincsGolfCandidate.Sparse2928.JointCoupling.compare_coin
