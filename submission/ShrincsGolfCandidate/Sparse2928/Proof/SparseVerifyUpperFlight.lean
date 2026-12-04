import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperOne
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open _root_.Sparse2928.Digits VerifyWotsDigitStep
set_option maxRecDepth 16000
set_option maxHeartbeats 900000

structure Flight where
  root:Option Node129
  blocks:Nat
  queries:Nat

def flight (ans:Tape) (p:Wire.Decoded) (pos:Fin (2^36)):List (Fin 4)→Nat→Node129→Flight
  | [],_,x=>⟨some x,0,0⟩
  | l::ls,n,x=>match result ans n p pos l x with
    | none=>⟨none,1,1⟩
    | some y=>
      let tail:=flight ans p pos ls (n+rate false l) y
      ⟨tail.root,rate true l+tail.blocks,rate false l+tail.queries⟩

def fromLayer (l:Fin 4):List (Fin 4):=(List.finRange 4).drop l.val
theorem order (l:Fin 4):fromLayer l=l::(if h:l.val+1<4 then fromLayer ⟨l.val+1,h⟩ else []):=by fin_cases l <;> decide +kernel

def next (p:Wire.Decoded) (pos:Fin (2^36)) (s:Option Node129) (l:Fin 4):PublicVerify.M (Option Node129):=
  match s with
  | none=>pure none
  | some x=>PublicVerify.upper p l (index pos l) x

private theorem none_steps (h:Hash) (p:Wire.Decoded) (pos:Fin (2^36)) (ls:List (Fin 4)):
    evalWithAnswerFn h (ls.foldlM (next p pos) none)=none:=by
  induction ls with
  | nil=>rfl
  | cons l ls ih=>rw [List.foldlM_cons,evalWithAnswerFn_bind];exact ih

theorem folded (h:Hash) (p:Wire.Decoded) (pos:Fin (2^36)) (ls:List (Fin 4)) (n:Nat) (x:Node129):
    evalWithAnswerFn h (ls.foldlM (next p pos) (some x))=(flight (fun _=>h) p pos ls n x).root:=by
  induction ls generalizing n x with
  | nil=>rfl
  | cons l ls ih=>
    rw [List.foldlM_cons,evalWithAnswerFn_bind,show next p pos (some x) l=PublicVerify.upper p l (index pos l) x from rfl,
      eval_round h n,flight]
    cases eq:result (fun _=>h) n p pos l x with
    | none=>exact none_steps h p pos ls
    | some y=>exact ih (n+rate false l) y

def allowed (f:Fin 4→Nat) (ls:List (Fin 4)):Nat:=(ls.map f).sum
theorem bound (ans:Tape) (p:Wire.Decoded) (pos:Fin (2^36)) (ls:List (Fin 4)) (n:Nat) (x:Node129):
    (flight ans p pos ls n x).blocks≤allowed (rate true) ls ∧ (flight ans p pos ls n x).queries≤allowed (rate false) ls:=by
  induction ls generalizing n x with
  | nil=>exact ⟨le_rfl,le_rfl⟩
  | cons l ls ih=>
    simp only [allowed,List.map_cons,List.sum_cons,flight]
    cases e:result ans n p pos l x with
    | none=>dsimp;unfold rate;omega
    | some y=>exact ⟨Nat.add_le_add_left (ih (n+rate false l) y).1 _,Nat.add_le_add_left (ih (n+rate false l) y).2 _⟩

def verdict (pk:PublicKey) (r:Option Node129):Bool:=r.any fun x=>decide (Spec.packNode16 (node129To128 x)=pk)

end ShrincsGolfCandidate.Sparse2928.VerifyUpperLoop
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperLoop.folded
