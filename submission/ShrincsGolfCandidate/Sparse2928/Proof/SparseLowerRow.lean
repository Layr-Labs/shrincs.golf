import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerExpr
import ShrincsGolfCandidate.Sparse2928.Proof.SparsePublicSign
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf OracleComp V3.Requests PublicVerify PublicSign
set_option maxHeartbeats 700000
set_option maxRecDepth 10000
variable {K : Type}

def climbChain (kind layer index digit : Nat) (addr : Word) (start : Nat) (x : Expr K) : Nat→Expr K
  | 0=>x
  | n+1=>climbChain kind layer index digit addr (start+1) (.single ⟨kind,layer,index,digit,start,addr⟩ x) n

theorem climb_value (h : Hash) (v : K→Node129) (kind layer index d : Nat) (addr : Word) (start : Nat) (x : Expr K) (n : Nat) :
    (climbChain kind layer index d addr start x n).value h v = Frames.walk h kind layer index d addr start (x.value h v) n := by
  induction n generalizing start x with
  | zero=>rfl
  | succ n ih=>exact ih _ _

def joinAt (kind layer ix level : Nat) (addr : Word) (x y : Expr K) : Expr K :=
  let f : Binary:=⟨kind,layer,ix/2,level,addr⟩
  if ix%2=0 then .join f x y else .join f y x

theorem join_value (h : Hash) (v : K→Node129) (kind layer ix level : Nat) (addr : Word) (x y : Expr K) :
    run h (parent kind layer ix level addr (x.value h v) (y.value h v))=(joinAt kind layer ix level addr x y).value h v := by
  by_cases short:kind=2 ∨ kind=6 ∨ (kind=5 ∧ layer=0 ∧ level=0) <;> by_cases e:ix%2=0 <;>
    simp only [run,parent,ordered,joinAt,e,if_true,if_false,evalWithAnswerFn_bind,evalWithAnswerFn_pure,eval_queryH,Expr.value,Binary.query,Binary.short,project,short,decide_true,decide_false,Bool.false_eq_true]

/-- Interpret a left-folded public walk using the same chronological list of gates. -/
theorem fold_realize {J : Type} (h : Hash) (v : K→Node129) (items : List J) (u : Expr K)
    (f : Node129→J→M Node129) (g : Expr K→J→Expr K)
    (step : ∀x j,run h (f (x.value h v) j)=(g x j).value h v) :
    run h (items.foldlM f (u.value h v))=(items.foldl g u).value h v := by
  induction items generalizing u with
  | nil=>rfl
  | cons j js ih=>
    change evalWithAnswerFn h (f (u.value h v) j >>= (js.foldlM f ·))=_
    rw [evalWithAnswerFn_bind]
    change run h (js.foldlM f (run h (f (u.value h v) j)))=_
    rw [step];exact ih _

def rowStart {s : GuardShape} (n : Fin 11) (r : OpenRow s) (given : Coordinate s→Expr K) (child : Option (Expr K)) :=
  let addr := BitVec.ofNat 64 (r.pos.val+2^48*r.owner.addr)
  let d:=Fin.last s.depth
  let m:=r.word.val d
  let tip:=climbChain 3 n.val r.edge.val d.val addr (s.caps d-m) (given d) m
  match child with
  | none=>Expr.single ⟨4,n.val,r.edge.val,0,0,addr⟩ tip
  | some y=>Expr.join ⟨4,n.val,r.edge.val,0,addr⟩ tip y

def rowStep {s : GuardShape} (n : Fin 11) (r : OpenRow s) (given : Coordinate s→Expr K) (cur : Expr K) (j : Fin s.depth) :=
  let addr := BitVec.ofNat 64 (r.pos.val+2^48*r.owner.addr)
  let ix:=r.edge.val/2^(s.depth-1-j.val)
  let c:=s.caps j.castSucc
  let w:=r.word.val j.castSucc
  let left:=climbChain 3 n.val ix j.val addr 0 cur c
  let side:=climbChain 3 n.val (ix^^^1) j.val addr (c-w) (given j.castSucc) w
  joinAt 5 n.val ix j.val addr left side

def rowTree {s : GuardShape} (n : Fin 11) (r : OpenRow s) (given : Coordinate s→Expr K) (child : Option (Expr K)) :=
  (List.finRange s.depth).reverse.foldl (rowStep n r given) (rowStart n r given child)

theorem row_value {s : GuardShape} (h : Hash) (v : K→Node129) (n : Fin 11) (r : OpenRow s)
    (given : Coordinate s→Expr K) (child : Option (Expr K)) :
    run h (row n r (fun i=>(given i).value h v) (child.map (Expr.value h v)))=(rowTree n r given child).value h v := by
  let addr := BitVec.ofNat 64 (r.pos.val+2^48*r.owner.addr)
  let ix:=r.edge.val
  let d:=Fin.last s.depth
  let m:=r.word.val d
  let tip:=climbChain 3 n.val ix d.val addr (s.caps d-m) (given d) m
  let climb (cur:Node129) (j:Fin s.depth) := do
    let i:=ix/2^(s.depth-1-j.val)
    let c:=s.caps j.castSucc;let e:=r.word.val j.castSucc
    let left←walk 3 n.val i j.val addr 0 cur c
    let side←walk 3 n.val (i^^^1) j.val addr (c-e) ((given j.castSucc).value h v) e
    parent 5 n.val i j.val addr left side
  have step (x : Expr K) (j : Fin s.depth) : run h (climb (x.value h v) j)=(rowStep n r given x j).value h v := by
    simp only [climb,run,evalWithAnswerFn_bind,eval_walk]
    unfold rowStep
    rw [←join_value,climb_value,climb_value]
  have hd:=fold_realize h v (List.finRange s.depth).reverse (rowStart n r given child) climb (rowStep n r given) step
  apply Eq.trans _ hd
  unfold row
  simp only [run,evalWithAnswerFn_bind,eval_walk,eval_queryH]
  let tipV:=Frames.walk h 3 n.val ix d.val addr (s.caps d-m) ((given d).value h v) m
  let req:=match child.map (Expr.value h v) with
    | none=>Frames.stepRequest 4 n.val ix 0 0 addr tipV
    | some y=>Frames.pairRequest 4 n.val ix 0 addr tipV y
  change run h ((List.finRange s.depth).reverse.foldlM climb (loNode129 (h req)))=
    run h ((List.finRange s.depth).reverse.foldlM climb ((rowStart n r given child).value h v))
  apply congrArg (fun z=>run h ((List.finRange s.depth).reverse.foldlM climb z))
  cases child with
  | none=>
    change loNode129 (h (Frames.stepRequest 4 n.val ix 0 0 addr tipV)) = loNode129 (h (Frames.stepRequest 4 n.val ix 0 0 addr (tip.value h v)))
    rw [show tip.value h v=tipV from climb_value ..]
  | some y=>
    change loNode129 (h (Frames.pairRequest 4 n.val ix 0 addr tipV (y.value h v))) = loNode129 (h (Frames.pairRequest 4 n.val ix 0 addr (tip.value h v) (y.value h v)))
    rw [show tip.value h v=tipV from climb_value ..]
end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.row_value
