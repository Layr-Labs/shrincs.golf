import ShrincsGolfCandidate.Caps2833.Signer.Grind
import ShrincsGolfCandidate.Caps2833.TreeCharges
import ShrincsGolfCandidate.Caps2833.Logical.Count
import ShrincsGolfCandidate.Caps2833.Logical.Honest
import ShrincsGolfCandidate.Caps2833.Signer.ForestEval
import ShrincsGolfCandidate.Caps2833.Logical.Digits

set_option Elab.async false

section

noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer
open ShrincsGolf OracleComp OracleSpec Logical
set_option autoImplicit false
set_option maxHeartbeats 1300000

private theorem attempt_counter (s : Layer) (paths : List (List Nat)) (a : Nat) (outer : List Nat)
    (c : Nat) (v : Dig) (o : Opening) (h : attempt s paths a outer c v=some o) : o.counter=c := by
  unfold attempt at h
  cases e : readRank s (project 112 v) with
  | none => simp [e] at h
  | some t => rcases t with ⟨i,k⟩;by_cases eq : i=a%s.divisor <;> simp [e,eq] at h;subst o;rfl

/-- The signer pays every digest attempt through the first hit, or the full finite cap on a miss. -/
theorem grind_charge (h : Hash) (p : Position) (l : Fin 4) (child : Dig) (a : Nat)
    (outer : List Nat) (paths : List (List Nat)) (n c : Nat) :
    let pg:=grindProgram p l child a outer paths n c
    match evalWithAnswerFn h pg with
    | none => blocks h pg=n
    | some o => c≤o.counter ∧ o.counter<c+n ∧ c+blocks h pg=o.counter+1 := by
  induction n generalizing c with
  | zero=>rfl
  | succ n ih=>
    let args:=attempt (params (route p) l) paths a outer c
      (h (digestQuery l (leafId p l) (treeId p l) c child))
    have hb : (digestQuery l (leafId p l) (treeId p l) c child).blocks = 1 := rfl
    simp only [grindProgram,evalWithAnswerFn_bind,eval_ask,blocks_bind,blocks_ask,hb]
    cases eq : attempt (params (route p) l) paths a outer c
        (h (digestQuery l (leafId p l) (treeId p l) c child)) with
    | some o=>
      have counter:=attempt_counter _ _ _ _ _ _ o eq
      simp only [evalWithAnswerFn_pure,blocks_pure,Nat.add_zero]
      omega
    | none=>
      have rest:=ih (c+1)
      cases result : evalWithAnswerFn h (grindProgram p l child a outer paths n (c+1)) with
      | none=>simp only [result] at rest ⊢;omega
      | some o=>simp only [result] at rest ⊢;omega

private theorem success_charge (h : Hash) (p : Position) (l : Fin 4) (child : Dig) (a : Nat)
    (outer : List Nat) (paths : List (List Nat)) (n : Nat) (o : Opening)
    (hit : evalWithAnswerFn h (grindProgram p l child a outer paths n 0)=some o) :
    blocks h (grindProgram p l child a outer paths n 0)=o.counter+1 := by
  have g:=grind_charge h p l child a outer paths n 0
  dsimp only at g
  rw [hit] at g
  simpa only [Nat.zero_add] using g.2.2

theorem layer_charge (h : Hash) (sk : SecretKey) (p : Position) (l : Fin 4) (child : Dig) (o : Opening)
    (hit : (evalWithAnswerFn h (layerProgram sk p l child)).2=some o) :
    blocks h (layerProgram sk p l child)=(TreeCharges.totals (route p) l).2+o.counter+1 := by
  let pg:=treeProgram sk (route p) l (treeId p l) (some (leafId p l))
  let t:=evalWithAnswerFn h pg
  have treeCost:=(TreeCharges.program_cost h sk (route p) l (treeId p l) (some (leafId p l))).2
  simp only [layerProgram,evalWithAnswerFn_bind,blocks_bind,treeCost] at hit ⊢
  cases eq : t.auth with
  | nil=>simp [pg,t] at eq; simp [eq] at hit
  | cons a xs=>
    change (evalWithAnswerFn h (match t.auth with | []=>pure (t.root,none) | y::ys => _)).2=some o at hit
    rw [eq] at hit
    simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure] at hit
    simp only [blocks_bind,blocks_pure,Nat.add_zero]
    have g:=success_charge h p l child a xs t.paths ((params (route p) l).block*183) o hit
    change (TreeCharges.totals (route p) l).2+blocks h (grindProgram p l child a xs t.paths ((params (route p) l).block*183) 0)=_
    rw [g,Nat.add_assoc]

#print axioms grind_charge
#print axioms layer_charge
end ShrincsGolfCandidate.Caps2833.Signer
end
end

section

noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer
open ShrincsGolf OracleComp OracleSpec Logical
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem grind_max (h : Hash) (p : Position) (l : Fin 4) (child : Dig) (a : Nat)
    (xs : List Nat) (paths : List (List Nat)) (n : Nat) :
    blocks h (grindProgram p l child a xs paths n 0)≤n := by
  have g:=grind_charge h p l child a xs paths n 0
  dsimp only at g
  cases eq:evalWithAnswerFn h (grindProgram p l child a xs paths n 0) <;> rw [eq] at g <;> omega

theorem layer_upper (h : Hash) (sk : SecretKey) (p : Position) (l : Fin 4) (child : Dig) :
    blocks h (layerProgram sk p l child)≤(TreeCharges.totals (route p) l).2+wotsReads h sk p l child := by
  unfold wotsReads
  cases fit:signOpening h (start h sk) p l child with
  | some opening=>
    have h':(evalWithAnswerFn h (layerProgram sk p l child)).2=some opening:=by rw [layer_eval];exact fit
    rw [layer_charge h sk p l child opening h']
    simp [Nat.add_assoc]
  | none=>
    let pg:=treeProgram sk (route p) l (treeId p l) (some (leafId p l))
    let t:=evalWithAnswerFn h pg
    have tc:=(TreeCharges.program_cost h sk (route p) l (treeId p l) (some (leafId p l))).2
    simp only [layerProgram,blocks_bind,tc]
    cases eq:t.auth with
    | nil=>simp [pg,t] at eq;simp [eq,blocks_pure]
    | cons a xs=>
      simp only [blocks_bind,blocks_pure,Nat.add_zero]
      exact Nat.add_le_add_left (grind_max h p l child a xs t.paths _) _

#print axioms layer_upper
end ShrincsGolfCandidate.Caps2833.Signer
end
end

section

noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer
open ShrincsGolf OracleComp OracleSpec Logical
set_option autoImplicit false

def afterForest (sk : SecretKey) : Option Forest.Signed → OracleComp HashSpec (Option (Bytes 2833))
  | none => pure none
  | some f => do
    let t ← htProgram sk f.decode.position f.claim
    return t.map (fun v => F5Caps2833.Wire.encode f.decode.route
      (material f.decode.route f.salt f.openings v))

def signProgram (sk : SecretKey) (msg : Message) := Forest.signM sk msg >>= afterForest sk

theorem sign_eval (h : Hash) (sk : SecretKey) (msg : Message) :
    evalWithAnswerFn h (signProgram sk msg) = Logical.sign h sk msg := by
  simp only [signProgram,evalWithAnswerFn_bind,Forest.Evaluation.sign_eval,Logical.sign]
  cases picked : Forest.sign h sk msg with
  | none => rfl
  | some f =>
    simp only [afterForest,evalWithAnswerFn_bind,ht_eval,evalWithAnswerFn_pure]
    change Option.map _ (htSign h sk f.decode.position f.claim) = (htSign h sk f.decode.position f.claim).bind _
    cases htSign h sk f.decode.position f.claim <;> rfl

#print axioms sign_eval
end ShrincsGolfCandidate.Caps2833.Signer
end
end
