/-
EXT stream (extraction / classification). First bridge lemmas between SPEC-B's verifier programs
(`BigRung/Spec`, programs over the oracle with the trace calculus `Spec.eval` / `Spec.qtrace` of
`Spec/OneTime.lean`) and the abstract interface of `Sec/Extract`.

The two primitives every part of the verifier is made of:
* `Spec.walk w0 c p v n` (chain steps of one of the classes OSTEP / FSTEP / FGSTEP, by the first word
  `w0`) evaluates to `Extract.walk` of the step function `stepFn hash w0 c`, and its oracle inputs are the
  framed `walkCalls`, in order;
* `Spec.climb nw pos path e node n` (the Merkle climb of ONODE / FNODE) evaluates to `Extract.climb` of
  the node function `nodeFn hash nw` from index `pos / 2^e`, and its oracle inputs are the framed
  `climbCalls`, in order.

These are the lemmas from which the bridge "`Spec.verify` accepts ⟹ `Scheme.Accepts`, and
`Spec.qtrace hash (Spec.verify ..)` is the framed `Scheme.trace`" is assembled (list at the end of
`Classification.lean`); they depend on nothing of SPEC-B that is marked provisional except the two
query constructors `stepQuery`, `nodeQuery`.
-/
import ShrincsGolfCandidate.BigRung.Spec.Trees
import ShrincsGolfCandidate.BigRung.Sec.Extract.Walk
import ShrincsGolfCandidate.BigRung.Sec.Extract.Merkle

namespace ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge

open ShrincsGolf

variable (hash : Hash)

/-! ### Chain walks -/

/-- The chain-step function of first word `w0` and chain `c` under `hash`: position `p`, value `v`. -/
def stepFn (w0 c : ℕ) : ℕ → BitVec 129 → BitVec 129 :=
  fun p v => Spec.T129 (hash (Spec.stepQuery w0 c p v))

/-- The oracle input of a chain-step call. -/
def stepFrame (w0 c : ℕ) (s : StepCall (BitVec 129)) : Query := Spec.stepQuery w0 c s.pos s.val

/-- SPEC-B's chain walk computes the abstract walk of the step function. -/
theorem eval_walk (w0 c p : ℕ) (v : BitVec 129) (n : ℕ) :
    Spec.eval hash (Spec.walk w0 c p v n) = walk (stepFn hash w0 c) p n v := by
  induction n generalizing p v with
  | zero => rfl
  | succ n ih =>
    simp only [Spec.walk]
    rw [Spec.eval_ask_bind, ih]
    rfl

/-- The oracle inputs of SPEC-B's chain walk are the framed calls of the abstract walk, in order. -/
theorem qtrace_walk (w0 c p : ℕ) (v : BitVec 129) (n : ℕ) :
    Spec.qtrace hash (Spec.walk w0 c p v n) =
      (walkCalls (stepFn hash w0 c) p n v).map (stepFrame w0 c) := by
  induction n generalizing p v with
  | zero => rfl
  | succ n ih =>
    simp only [Spec.walk]
    rw [Spec.qtrace_ask_bind, ih]
    rfl

/-! ### Merkle climbs -/

/-- The node function with first words `nw e g` under `hash`: height `e`, index `g`, left, right. -/
def nodeFn (nw : ℕ → ℕ → ℕ) : ℕ → ℕ → BitVec 128 → BitVec 128 → BitVec 128 :=
  fun e g l r => Spec.T128 (hash (Spec.nodeQuery (nw e g) l r))

/-- The oracle input of a node call. -/
def nodeFrame (nw : ℕ → ℕ → ℕ) (c : NodeCall (BitVec 128)) : Query :=
  Spec.nodeQuery (nw c.height c.index) c.left c.right

theorem div_pow_succ (pos e : ℕ) : pos / 2 ^ (e + 1) = pos / 2 ^ e / 2 := by
  rw [Nat.div_div_eq_div_mul, pow_succ]

/-- One climb step of the node function, as SPEC-B's `climb` writes it. -/
theorem climbStep_nodeFn (nw : ℕ → ℕ → ℕ) (e u : ℕ) (x sib : BitVec 128) :
    climbStep (nodeFn hash nw) e u x sib =
      Spec.T128 (hash (if u % 2 = 1 then Spec.nodeQuery (nw (e + 1) (u / 2)) sib x
        else Spec.nodeQuery (nw (e + 1) (u / 2)) x sib)) := by
  unfold climbStep
  by_cases h : u % 2 = 1
  · rw [climbCall_odd h, if_pos h]
    rfl
  · rw [climbCall_even h, if_neg h]
    rfl

/-- The oracle input of one climb step, as SPEC-B's `climb` writes it. -/
theorem nodeFrame_climbCall (nw : ℕ → ℕ → ℕ) (e u : ℕ) (x sib : BitVec 128) :
    nodeFrame nw (climbCall e u x sib) =
      if u % 2 = 1 then Spec.nodeQuery (nw (e + 1) (u / 2)) sib x
        else Spec.nodeQuery (nw (e + 1) (u / 2)) x sib := by
  by_cases h : u % 2 = 1
  · rw [climbCall_odd h, if_pos h]
    rfl
  · rw [climbCall_even h, if_neg h]
    rfl

/-- SPEC-B's verifier climb computes the abstract climb of the node function, from the node of height
`e` and index `pos / 2^e`, with the path nodes `path[e']`. -/
theorem eval_climb (nw : ℕ → ℕ → ℕ) (pos : ℕ) (path : List (BitVec 128)) (e : ℕ) (node : BitVec 128)
    (n : ℕ) :
    Spec.eval hash (Spec.climb nw pos path e node n) =
      climb (nodeFn hash nw) (fun e' => path.getD e' 0) e (pos / 2 ^ e) n node := by
  induction n generalizing e node with
  | zero => rfl
  | succ n ih =>
    simp only [Spec.climb]
    rw [Spec.eval_ask_bind, ih, climb_succ, climbStep_nodeFn, div_pow_succ]

/-- The oracle inputs of SPEC-B's verifier climb are the framed node calls of the abstract climb. -/
theorem qtrace_climb (nw : ℕ → ℕ → ℕ) (pos : ℕ) (path : List (BitVec 128)) (e : ℕ) (node : BitVec 128)
    (n : ℕ) :
    Spec.qtrace hash (Spec.climb nw pos path e node n) =
      (climbCalls (nodeFn hash nw) (fun e' => path.getD e' 0) e (pos / 2 ^ e) n node).map
        (nodeFrame nw) := by
  induction n generalizing e node with
  | zero => rfl
  | succ n ih =>
    simp only [Spec.climb]
    rw [Spec.qtrace_ask_bind, ih, climbCalls, List.map_cons, nodeFrame_climbCall, climbStep_nodeFn,
      div_pow_succ]

end ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge

#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge.eval_walk
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge.qtrace_walk
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge.eval_climb
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge.qtrace_climb
