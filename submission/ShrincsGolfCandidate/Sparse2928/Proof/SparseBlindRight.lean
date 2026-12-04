import ShrincsGolfCandidate.Sparse2928.Proof.SparseBlindSigning
namespace ShrincsGolfCandidate.V3.SparseBlindGame
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist BlindCore
set_option maxHeartbeats 250000
set_option maxRecDepth 6900
variable {L D : Type}

def rightTest : Test D→Test (L⊕D)
  | .single128 d x=>.single128 (.inr d) x
  | .single129 d x=>.single129 (.inr d) x
  | .pair128 a b ne x y=>.pair128 (.inr a) (.inr b) (fun eq=>ne (Sum.inr.inj eq)) x y

def rightTarget : Target D→Target (L⊕D)
  | .inl (d,b)=>.inl (.inr d,b)
  | .inr x=>.inr x

def rightQueries : QueryImpl (Blind D) (OracleComp (Blind (L⊕D)))
  | .inl (.inl w)=>(Blind (L⊕D)).query (.inl (.inl w))
  | .inl (.inr (.inl d))=>(Blind (L⊕D)).query (.inl (.inr (.inl (.inr d))))
  | .inl (.inr (.inr t))=>(Blind (L⊕D)).query (.inl (.inr (.inr (rightTest t))))
  | .inr (q,t)=>(Blind (L⊕D)).query (.inr (q,rightTarget t))

def keepLeft {α : Type} (left : Record L) (z : α × Record D × Bool) : α × Record (L⊕D) × Bool :=
  (z.1,Sum.elim left z.2.1,z.2.2)

theorem extended_update [DecidableEq L] [DecidableEq D] (left : Record L) (right : Record D) (d : D) (v : Option (BitVec 129)) :
    Function.update (Sum.elim left right) (.inr d) v=Sum.elim left (Function.update right d v) := by
  funext x;cases x with
  | inl a=>simp [Function.update]
  | inr b=>by_cases eq:b=d <;> simp [Function.update,eq]

private theorem right_hit (ll : Table L) (rr : Table D) (left : Record L) (right : Record D) (t : Test D) :
    (rightTest t).Hit (Sum.elim left right) (Sum.elim ll rr) ↔ t.Hit right rr := by cases t <;> rfl

private theorem right_resolve (lg : Table L) (g : Table D) (t : Target D) :
    resolveTarget (Sum.elim lg g) (rightTarget t)=resolveTarget g t := by
  rcases t with ⟨d,b⟩|x
  · cases b <;> rfl
  · rfl

theorem right_one [DecidableEq L] [DecidableEq D] (lg : Table L) (g : Table D)
    (base : Hash) (left : Record L) (right : Record D) (bad : Bool) (q : (Blind D).Domain) :
    (simulateQ (fixedMonitor (Sum.elim lg g) base) (rightQueries q)).run (Sum.elim left right,bad)=
      keepLeft left <$> ((fixedMonitor g base q).run (right,bad)) := by
  rcases q with ((w|d|t)|⟨q,t⟩)
  · rcases w with n|v <;> simp only [rightQueries,simulateQ_spec_query,fixedMonitor,records,StateT.run,
      Functor.map_map,keepLeft,map_pure] <;> rfl
  · simp only [rightQueries,simulateQ_spec_query,fixedMonitor,records,StateT.run,map_pure,keepLeft,extended_update]
    rfl
  · simp only [rightQueries,simulateQ_spec_query,fixedMonitor,records,StateT.run,map_pure,keepLeft,
      Bool.decide_congr (right_hit lg g left right t)]
  · simp only [rightQueries,simulateQ_spec_query,fixedMonitor,StateT.run,map_pure,keepLeft,right_resolve]

theorem right_fixed {α : Type} [DecidableEq L] [DecidableEq D] (lg : Table L) (g : Table D)
    (base : Hash) (left : Record L) (right : Record D) (bad : Bool) (p : OracleComp (Blind D) α) :
    (simulateQ (fixedMonitor (Sum.elim lg g) base) (simulateQ rightQueries p)).run (Sum.elim left right,bad)=
      keepLeft left <$> (simulateQ (fixedMonitor g base) p).run (right,bad) := by
  induction p using OracleComp.inductionOn generalizing right bad with
  | pure a=>simp [keepLeft]
  | query_bind q k ih=>
    simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind,right_one,bind_map_left,map_bind]
    apply bind_congr
    intro x
    exact ih x.1 x.2.1 x.2.2

end ShrincsGolfCandidate.V3.SparseBlindGame
#print axioms ShrincsGolfCandidate.V3.SparseBlindGame.right_fixed
