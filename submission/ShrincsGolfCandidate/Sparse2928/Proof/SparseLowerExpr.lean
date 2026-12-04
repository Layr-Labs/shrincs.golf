import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerFrames
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf V3.Requests

structure Unary where
  kind : Nat
  layer : Nat
  index : Nat
  digit : Nat
  round : Nat
  addr : Word

def Unary.query (f : Unary) := Frames.stepRequest f.kind f.layer f.index f.digit f.round f.addr

structure Binary where
  kind : Nat
  layer : Nat
  index : Nat
  level : Nat
  addr : Word

def Binary.query (f : Binary) := Frames.pairRequest f.kind f.layer f.index f.level f.addr

def Binary.short (f : Binary) : Prop := f.kind=2 ∨ f.kind=6 ∨ (f.kind=5 ∧ f.layer=0 ∧ f.level=0)
instance (f : Binary) : Decidable f.short := by unfold Binary.short;infer_instance

def project (short : Bool) (a : BitVec 256) : Node129 := if short then Frames.asWide (loNode a) else loNode129 a

inductive Expr (K : Type) where
  | label (name : K)
  | single (frame : Unary) (child : Expr K)
  | join (frame : Binary) (left right : Expr K)

variable {K : Type}
def Expr.value (h : Hash) (inputs : K→Node129) : Expr K→Node129
  | .label k=>inputs k
  | .single f a=>loNode129 (h (f.query (a.value h inputs)))
  | .join f a b=>project (decide f.short) (h (f.query (a.value h inputs) (b.value h inputs)))

def Expr.labels : Expr K→List K
  | .label a=>[a]
  | .single _ a=>a.labels
  | .join _ a b=>a.labels++b.labels

structure Comparison where
  short : Bool
  left : Query
  right : Query

def Comparison.hit (c : Comparison) (h : Hash) := c.left≠c.right ∧ project c.short (h c.left)=project c.short (h c.right)

def Expr.comparisons (h : Hash) (x y : K→Node129) : Expr K→List Comparison
  | .label _=>[]
  | .single f a=>a.comparisons h x y++[⟨false,f.query (a.value h x),f.query (a.value h y)⟩]
  | .join f a b=>a.comparisons h x y++b.comparisons h x y++[⟨decide f.short,
      f.query (a.value h x) (b.value h x),f.query (a.value h y) (b.value h y)⟩]

theorem bind_tree (h : Hash) (x y : K→Node129) (tree : Expr K) (same : tree.value h x=tree.value h y) :
    (∀k∈tree.labels,x k=y k) ∨ ∃c∈tree.comparisons h x y,c.hit h := by
  induction tree with
  | label n=>
    left;intro j hj
    have e:j=n:=by simpa [Expr.labels] using hj
    subst j;exact same
  | single f a ih=>
    let left:=f.query (a.value h x);let right:=f.query (a.value h y)
    by_cases e:left=right
    · have pair:=unary_injective f.kind f.layer f.index f.digit f.round f.addr e
      rcases ih pair with ok|⟨c,mem,hit⟩
      · exact Or.inl ok
      · exact Or.inr ⟨c,List.mem_append_left _ mem,hit⟩
    · right;refine ⟨⟨false,left,right⟩,List.mem_append_right _ (List.mem_singleton_self _),e,same⟩
  | join f a b ia ib=>
    let left:=f.query (a.value h x) (b.value h x);let right:=f.query (a.value h y) (b.value h y)
    by_cases e:left=right
    · obtain ⟨ea,eb⟩:=binary_injective f.kind f.layer f.index f.level f.addr _ _ _ _ e
      rcases ia ea with ca|⟨c,mem,hit⟩
      · rcases ib eb with cb|⟨c,mem,hit⟩
        · left;intro k hk;rcases List.mem_append.mp hk with ka|kb;exact ca k ka;exact cb k kb
        · exact Or.inr ⟨c,List.mem_append_left _ (List.mem_append_right _ mem),hit⟩
      · exact Or.inr ⟨c,List.mem_append_left _ (List.mem_append_left _ mem),hit⟩
    · exact Or.inr ⟨⟨_,left,right⟩,List.mem_append_right _ (List.mem_singleton_self _),e,same⟩

end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.bind_tree
