import ShrincsGolfCandidate.Caps2833.Security.SaltSigner

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.Issued
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Forest ForestRecipe CacheWalk
open F5_2871.SecPlanting F5_2871.SecTransfer PacketWords GameLog LabelSession
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

theorem interact_price {A:Type} (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (b:Words E)
 (z:JointCells.Seeds) (p:OracleComp SharedCoins.API A) (log:SigningLog sizes):
 price t (fullHash E t b) (interact z p log)≤calls (fullHash E t b)
     (SharedCoins.activity (staged verifier z (familyAt t)) p log):=by
 induction p using OracleComp.inductionOn generalizing log with
 | pure x=>rfl
 | query_bind q tail ih=>
   cases q with
   | inl r=>
     simp only [interact,SharedCoins.activity,construct_query_bind,price_bind,RawCalls.bind_calls,price_sha,sha_run]
     exact Nat.add_le_add_left (ih _ _) _
   | inr m=>
     simp only [interact,SharedCoins.activity,construct_query_bind,price_bind,RawCalls.bind_calls,issue_run E all]
     exact Nat.add_le_add (issue_price E all t b z m) (ih _ _)

theorem game_price (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (b:Words E)
 (z:JointCells.Seeds) (plan:SharedCoins.Plan):
 price t (fullHash E t b) (completeGame z plan)≤calls (fullHash E t b) (SharedCoins.publicCode plan (z,familyAt t)):=by
 simp only [completeGame,SharedCoins.publicCode,SharedCoins.publicPlay,price_bind,RawCalls.bind_calls,key_run E all,interact_run E all,
   show (staged verifier z (familyAt t)).key=Labelled.publicKey (familyAt t) from rfl,
   show (staged verifier z (familyAt t)).check=verifier from rfl]
 apply Nat.add_le_add (show price t (fullHash E t b) key≤_ from Nat.zero_le _)
 apply Nat.add_le_add (interact_price E all t b z _ [])
 generalize akey:evalWithAnswerFn (fullHash E t b) (Labelled.publicKey (familyAt t))=pk
 generalize code:evalWithAnswerFn (fullHash E t b) (SharedCoins.activity (staged verifier z (familyAt t)) (plan pk) [])=out
 obtain ⟨(_|f),log⟩:=out
 · rfl
 · simp only [price_bind,RawCalls.bind_calls,hash_price,price_pure,RawCalls.pure_calls,le_refl]

/-- Every passage through the blind simulator is now stopped at its first
unaffordable SHA instruction. Label disclosures do not consume query fuel. -/
def limited {A:Type} (p:OracleComp Effects A):Nat→OracleComp Effects (Option A):=
 OracleComp.construct (fun x _=>pure (some x)) (fun q _ next fuel=>match q with
 | .inl r=>match fuel with
   | 0=>pure none
   | k+1=>do let v←sha r; next v k
 | .inr d=>do let v←label d;next v fuel) p

theorem limit_run {A:Type} (t:Table Vertex) (h:Hash) (p:OracleComp Effects A) (Q:Nat):
 run t h (limited p Q)=if price t h p≤Q then some (run t h p) else none:=by
 induction p using OracleComp.inductionOn generalizing Q with
 | pure x=>simp only [limited,construct_pure,pure_run,price_pure,Nat.zero_le,if_true]
 | query_bind q tail ih=>
   cases q with
   | inl r=>
     cases Q with
     | zero=>change none=if 1+price t h (tail (h r))≤0 then some _ else none
             rw [if_neg (by omega)]
     | succ k=>
       change run t h (limited (tail (h r)) k)=if 1+price t h (tail (h r))≤k+1 then some (run t h (tail (h r))) else none
       rw [ih];by_cases yes:price t h (tail (h r))≤k <;>simp [yes,show (1+price t h (tail (h r))≤k+1)↔price t h (tail (h r))≤k by omega]
   | inr d=>exact ih (t d) Q

private theorem cap_mono (o:Bool) (x y b:Nat) (le:x≤y)
 (ok:QueryLimit.answer (if y≤b then some o else none)=true):
 (if x≤b then some o else none)=some true:=by
 by_cases pay:y≤b
 · rw [if_pos pay] at ok;rw [if_pos (le.trans pay)];exact congrArg some ok
 · rw [if_neg pay] at ok;contradiction

attribute [local irreducible] SharedCoins.publicCode SharedCoins.publicPlay evalWithAnswerFn price completeGame

theorem eligible (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (b:Words E)
 (z:JointCells.Seeds) (plan:SharedCoins.Plan) (Q:Nat)
 (won:QueryLimit.answer (evalWithAnswerFn (fullHash E t b) (SharedCoins.eventCode plan Q (z,familyAt t)))=true):
 run t (fullHash E t b) (limited (completeGame z plan) Q)=some true:=by
 change QueryLimit.answer (evalWithAnswerFn _ (QueryLimit.stop (SharedCoins.publicCode plan (z,familyAt t)) Q))=true at won
 rw [QueryLimit.stop_eval] at won
 rw [limit_run,game_run E all]
 exact cap_mono _ _ _ _ (game_price E all t b z plan) won

#print axioms eligible
end
end ShrincsGolfCandidate.Caps2833.Security.Issued
