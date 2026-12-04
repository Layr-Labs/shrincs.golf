import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerBinding
import ShrincsGolfCandidate.V3.SecFinishTransfer
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf OracleComp V3.Requests PublicVerify PublicSign
open V3.SecFinish (queryTrace queryTrace_bind_final)
set_option maxHeartbeats 650000
set_option maxRecDepth 8000
variable {K J : Type}

def Expr.Allowed (h : Hash) (v : K → Node129) (P : Query → Prop) : Expr K → Prop
  | .label _ => True
  | .single f a => a.Allowed h v P ∧ P (f.query (a.value h v))
  | .join f a b => a.Allowed h v P ∧ b.Allowed h v P ∧ P (f.query (a.value h v) (b.value h v))

def Allows {A : Type} (h : Hash) (P : Query → Prop) (act : M A) := ∀q∈queryTrace h act, P q

theorem split_allows {A B : Type} (h : Hash) (P : Query → Prop) (act : M A) (next : A → M B)
    (ok : Allows h P (act >>= next)) : Allows h P act ∧ Allows h P (next (run h act)) := by
  unfold Allows at *
  rw [queryTrace_bind_final] at ok
  exact ⟨fun q m=>ok q (List.mem_append_left _ m),fun q m=>ok q (List.mem_append_right _ m)⟩

theorem one_allowed (h : Hash) (P : Query→Prop) (q : Query) (ok : Allows h P (V3.Spec.queryH q)) : P q :=
  ok q (List.mem_singleton_self _)

theorem fold_allowed (h : Hash) (v : K→Node129) (P : Query→Prop) (items : List J) (u : Expr K)
    (f : Node129→J→M Node129) (g : Expr K→J→Expr K)
    (ret : ∀x j,run h (f (x.value h v) j)=(g x j).value h v)
    (extend : ∀x j,x.Allowed h v P→Allows h P (f (x.value h v) j)→(g x j).Allowed h v P)
    (base : u.Allowed h v P) (ok : Allows h P (items.foldlM f (u.value h v))) :
    (items.foldl g u).Allowed h v P := by
  induction items generalizing u with
  | nil=>exact base
  | cons j rest ih=>
    have step:=split_allows h P (f (u.value h v) j) (rest.foldlM f ·) ok
    apply ih (g u j) (extend u j base step.1)
    rw [←ret]
    exact step.2

theorem climb_allowed (h : Hash) (v : K→Node129) (P : Query→Prop)
    (kind layer index digit : Nat) (addr : Word) (start : Nat) (u : Expr K) (n : Nat)
    (base : u.Allowed h v P) (ok : Allows h P (walk kind layer index digit addr start (u.value h v) n)) :
    (climbChain kind layer index digit addr start u n).Allowed h v P := by
  induction n generalizing start u with
  | zero=>exact base
  | succ n ih=>
    let f : Unary := ⟨kind,layer,index,digit,start,addr⟩
    let nx:=Expr.single f u
    have step:=split_allows h P (V3.Spec.queryH (f.query (u.value h v)))
      (fun a=>walk kind layer index digit addr (start+1) (loNode129 a) n) ok
    exact ih (start+1) nx ⟨base,one_allowed h P _ step.1⟩ step.2

theorem join_allowed (h : Hash) (v : K→Node129) (P : Query→Prop)
    (kind layer ix level : Nat) (addr : Word) (x y : Expr K)
    (left : x.Allowed h v P) (right : y.Allowed h v P)
    (ok : Allows h P (parent kind layer ix level addr (x.value h v) (y.value h v))) :
    (joinAt kind layer ix level addr x y).Allowed h v P := by
  let f : Binary:=⟨kind,layer,ix/2,level,addr⟩
  by_cases side:ix%2=0
  · simp only [joinAt,side,if_true,Expr.Allowed]
    refine ⟨left,right,ok _ ?_⟩
    simp only [parent,ordered,side,if_true,queryTrace_bind_final]
    exact List.mem_append_left _ (List.mem_singleton_self _)
  · simp only [joinAt,side,if_false,Expr.Allowed]
    refine ⟨right,left,ok _ ?_⟩
    simp only [parent,ordered,side,if_false,queryTrace_bind_final]
    exact List.mem_append_left _ (List.mem_singleton_self _)

theorem comparison_allowed (h : Hash) (v real : K→Node129) (P : Query→Prop) (tree : Expr K)
    (ok : tree.Allowed h v P) (c : Comparison) (mem : c∈tree.comparisons h v real) : P c.left := by
  induction tree with
  | label j=>simp [Expr.comparisons] at mem
  | single f a ih=>
    rcases List.mem_append.mp mem with inChild|one
    · exact ih ok.1 inChild
    · rw [List.mem_singleton] at one;subst c;exact ok.2
  | join f a b ia ib=>
    rcases List.mem_append.mp mem with pair|one
    · rcases List.mem_append.mp pair with lmem|rmem
      · exact ia ok.1 lmem
      · exact ib ok.2.1 rmem
    · rw [List.mem_singleton] at one;subst c;exact ok.2.2
end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.comparison_allowed
