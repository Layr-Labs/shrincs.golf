import ShrincsGolfCandidate.Caps2833.Security.NarrowSigner

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.Issued
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind
open F5_2871.SecPlanting F5_2871.SecTransfer PacketWords
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev Plans:=Plan×Plan×Plan×Plan

def continueWith {A:Type} (p:Position) (l:Fin 4) (used:Nat) (child:Dig)
 (next:Plan→OracleComp Effects (Option A)):OracleComp Effects (Option A):=do
 let o←choose p l child
 match guarded p l used o with
 | none=>pure none
 | some a=>next a

def four (p:Position) (child:Dig):OracleComp Effects (Option Plans):=
 continueWith p 0 0 child fun a=>do
   let ra←parent p 0
   let x:=coarsePlan p 0 a
   continueWith p 1 x ra fun b=>do
     let rb←parent p 1
     let y:=x+coarsePlan p 1 b
     continueWith p 2 y rb fun c=>do
       let rc←parent p 2
       let z:=y+coarsePlan p 2 c
       continueWith p 3 z rc fun d=>pure (some (a,b,c,d))

def openFour (p:Position) (v:Plans):OracleComp Effects HT:=do
 let a←fill p 0 v.1
 let b←fill p 1 v.2.1
 let c←fill p 2 v.2.2.1
 let d←fill p 3 v.2.2.2
 pure ⟨a,b,c,d⟩

def expandFour (h:Hash) (s:StartFn) (p:Position) (v:Plans):HT:=
 ⟨expand h s p 0 v.1,expand h s p 1 v.2.1,expand h s p 2 v.2.2.1,expand h s p 3 v.2.2.2⟩

theorem open_run (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (b:Words E) (p:Position) (v:Plans):
 run t (fullHash E t b) (openFour p v)=expandFour (fullHash E t b) (fullStarts t) p v:=by
   simp only [openFour,bind_run,pure_run,fill_run E all,expandFour]

private def cellAt (t:Table Vertex) (h:Hash) (p:Position) (l:Fin 4) (used:Nat) (child:Dig):Option Plan:=
  guarded p l used (run t h (choose p l child))

private theorem cont_run {A:Type} (t:Table Vertex) (h:Hash) (p:Position) (l:Fin 4) (used:Nat) (child:Dig)
 (next:Plan→OracleComp Effects (Option A)):
 run t h (continueWith p l used child next)=(cellAt t h p l used child).bind (fun a=>run t h (next a)):=by
 rw [continueWith,bind_run];unfold cellAt;cases guarded p l used (run t h (choose p l child)) <;>rfl

private theorem liftCell {A B:Type} (E:Finset Query) (all:structuredQueries⊆E)
 (t:Table Vertex) (b:Words E) (p:Position) (l:Fin 4) (used:Nat) (child:Dig)
 (next:Plan→Option A) (target:Opening→Option B) (convert:A→B)
 (ih:∀a,(next a).map convert=target (expand (fullHash E t b) (fullStarts t) p l a)):
 ((cellAt t (fullHash E t b) p l used child).bind next).map convert =
   (capOpening p l used (signOpening (fullHash E t b) (fullStarts t) p l child)).bind target :=by
   rw [←guard_run E all t b p l used child]
   change ((cellAt _ _ _ _ _ _).bind next).map convert=((cellAt _ _ _ _ _ _).map _).bind target
   cases cellAt t (fullHash E t b) p l used child with
   | none=>rfl
   | some a=>exact ih a

theorem four_run (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (b:Words E) (p:Position) (child:Dig):
 let h:=fullHash E t b;let s:=fullStarts t
 (run t h (four p child)).map (expandFour h s p)=htSignWith h s p child :=by
   dsimp only
   simp only [four,cont_run,bind_run,parent_run E all,pure_run,htSignWith]
   apply liftCell E all t b p 0 0 child
   intro a
   apply liftCell E all t b p 1 (coarsePlan p 0 a) _
   intro b1
   apply liftCell E all t b p 2 (coarsePlan p 0 a + coarsePlan p 1 b1) _
   intro c
   apply liftCell E all t b p 3 (coarsePlan p 0 a + coarsePlan p 1 b1 + coarsePlan p 2 c) _
   intro d
   rfl

/-- No chain point from a candidate that fails the remaining aggregate counter
budget is exposed. All four ranks and the complete 182-block bound are settled
before the first WOTS cut is read. -/
def ht (p:Position) (child:Dig):OracleComp Effects (Option HT):=do
 let picked←four p child
 match picked with
 | none=>pure none
 | some v=>some <$> openFour p v

theorem ht_run (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (b:Words E) (p:Position) (child:Dig):
 run t (fullHash E t b) (ht p child)=htSignWith (fullHash E t b) (fullStarts t) p child :=by
 rw [←four_run E all t b p child,ht,bind_run]
 cases got:run t (fullHash E t b) (four p child) with
 | none=>rfl
 | some v=>simp only [map_eq_pure_bind,bind_run,pure_run,open_run E all,Option.map_some]

#print axioms ht_run
end
end ShrincsGolfCandidate.Caps2833.Security.Issued
