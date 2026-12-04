import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerForestTrace
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf OracleComp V3.Requests PublicVerify PublicSign
open V3.SecFinish (queryTrace)
set_option maxHeartbeats 850000
set_option maxRecDepth 9500
variable {K I : Type}

/-- A single authentic circuit gate, with the children determining its true addressed input. -/
inductive Gate (K : Type) where
  | single (f : Unary) (child : Expr K)
  | join (f : Binary) (left right : Expr K)

def Gate.tree : Gate K → Expr K
  | .single f a=>.single f a
  | .join f a b=>.join f a b

def Gate.children : Gate K → List (Expr K)
  | .single _ a=>[a]
  | .join _ a b=>[a,b]

def Gate.query (h : Hash) (v : K→Node129) : Gate K→Query
  | .single f a=>f.query (a.value h v)
  | .join f a b=>f.query (a.value h v) (b.value h v)

def Expr.gates : Expr K→List (Gate K)
  | .label _=>[]
  | .single f a=>.single f a :: a.gates
  | .join f a b=>.join f a b :: (a.gates++b.gates)

def SlotKnown (prior : I→SampleTape.Fields) (t : SampleTape.Fields) (k : Slot) : Prop :=
  (∀s j,midSlot s j=k → ∃i,registered s.castSucc (SampleTape.middleRow (prior i) s)
    (requestedAddr s.castSucc (SampleTape.middleRow t s) j) (middleShape.caps j-(SampleTape.middleRow t s).word.val j)) ∧
  (∀j,endSlot j=k → ∃i,registered (Fin.last 10) (SampleTape.terminalRow (prior i))
    (requestedAddr (Fin.last 10) (SampleTape.terminalRow t) j) (terminalShape.caps j-(SampleTape.terminalRow t).word.val j))

def Expr.Boundary (scope : K→Prop) : Expr K→Prop
  | .label k=>scope k
  | .single _ _ | .join _ _ _ =>True

/-- This local interface concerns one actual public hash call. It is required only when that call
projects to its genuine site's label. Its input labels must then match; immediate wire openings
have to be registered. The trace-level induction itself needs no independence assumptions. -/
def Guarded (h : Hash) (proposed genuine : K→Node129) (scope : K→Prop)
    (calls : List Query) (e : Expr K) :=
  ∀g∈e.gates,g.query h proposed∈calls → g.tree.value h proposed=g.tree.value h genuine →
    ∀p∈g.children,p.value h proposed=p.value h genuine ∧ p.Boundary scope

theorem backward (h : Hash) (v real : K→Node129) (scope : K→Prop) (calls : List Query) (e : Expr K)
    (clear : Guarded h v real scope calls e) (trace : e.Allowed h v (·∈calls))
    (root : e.value h v=e.value h real) (boundary : e.Boundary scope) : ∀k∈e.labels,scope k := by
  induction e with
  | label a=>intro k m;rw [show k=a from List.mem_singleton.mp m];exact boundary
  | single f child ih=>
    let g:=Gate.single f child
    have next:=clear g (List.mem_cons_self ..) trace.2 root child (List.mem_singleton_self _)
    exact ih (fun g m=>clear g (List.mem_cons_of_mem _ m)) trace.1 next.1 next.2
  | join f left right il ir=>
    let g:=Gate.join f left right
    have both:=clear g (List.mem_cons_self ..) trace.2.2 root
    have l:=both left (List.mem_cons_self ..)
    have r:=both right (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    intro k m
    rcases List.mem_append.mp m with lm|rm
    · exact il (fun g m=>clear g (List.mem_cons_of_mem _ (List.mem_append_left _ m))) trace.1 l.1 l.2 k lm
    · exact ir (fun g m=>clear g (List.mem_cons_of_mem _ (List.mem_append_right _ m))) trace.2.1 r.1 r.2 k rm

theorem forest_internal (t : SampleTape.Fields) (scope : Slot→Prop) : (forestTree t).Boundary scope := by
  have finish (x : Expr Slot) (j : Fin 6) : (outerTree t x j).Boundary scope := by
    unfold outerTree joinAt
    split <;> exact True.intro
  exact finish _ ⟨5,by decide⟩

/-- All 54 exact counter/exponent requirements used by the finite occupancy computation follow
from a matching honest forest root and clean gates on the literal public verifier's hash trace. -/
theorem accepted_registered (h : Hash) (sk : SecretKey) (prior : I→SampleTape.Fields)
    (t : SampleTape.Fields) (p : Wire.Decoded) (calls : List Query)
    (yes : run h (forest t p)=(run h (forestSign sk t)).1)
    (inside : ∀q∈queryTrace h (forest t p),q∈calls)
    (clear : Guarded h p.nodes (genuine h sk t p).nodes (SlotKnown prior t) calls (forestTree t)) :
    SampleTape.registeredRoute prior t := by
  have root:=yes.trans (genuine_root h sk t p).symm
  rw [actual_forest,actual_forest] at root
  have all:=backward h p.nodes (genuine h sk t p).nodes (SlotKnown prior t) calls (forestTree t)
    clear (forest_allowed h _ t p inside) root (forest_internal ..)
  constructor
  · intro s j
    have size : (midSlot s j).val<54 := by
      have:=j.isLt;change j.val<5 at this;unfold midSlot;dsimp only;omega
    exact (all _ (forest_guards t _ (by omega))).1 s j rfl
  · intro j
    have size : (endSlot j).val<4:=j.isLt
    exact (all _ (forest_guards t _ (by omega))).2 j rfl
end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.accepted_registered
