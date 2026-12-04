import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerBackward
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf V3.Requests V3.SparseBlindGame PublicVerify
open UpperSecurity (fullLabel fieldWide)
set_option maxHeartbeats 850000
set_option maxRecDepth 8500
variable {I K : Type}

theorem back_chain (c : TraceContext I K) (r : RowRef) (t : Word) (i : Fin 16) (j : Coordinate r.shape)
    (ix : ProperIndex r j i) (k n : Nat) (e : Expr K) (bound : k+n≤r.shape.caps j)
    (known : c.Checks e (chainAt r t i j k) false) :
    c.Checks (climbChain 3 r.number i j.val t k e n) (chainAt r t i j (k+n)) false := by
  induction n generalizing k e with
  | zero=>exact known
  | succ n ih=>
    let f : Unary:=⟨3,r.number,i,j,k,t⟩
    let step:=Expr.single f e
    have sz:=(shape_bounds r j).2.2
    let b : Fin 12:=⟨k,by omega⟩
    let a:=Physical.step r t i j b (c.val e)
    have w : wideOutput a.query=true :=actual_width _ _ _ a.fields rfl
    have ok : a.admissible:=⟨by change k<r.shape.caps j;omega,ix⟩
    have next : c.Checks step a.frame.site false :=
      back_single c a ok f e _ false known rfl w (List.mem_singleton_self _)
    have stage : (chainAt r t i j (k+1))=a.frame.site:=chain_succ r t i j b
    rw [←stage] at next
    rw [show k+(n+1)=k+1+n by omega]
    exact ih (k+1) step (by omega) next

theorem back_terminal (c : TraceContext I K) (t : Word) (i : Fin 16) (small : i.val<8) (e : Expr K)
    (known : c.Checks e (endpoint .terminal t i (Fin.last terminalShape.depth)) false) :
    c.Checks (.single ⟨4,10,i,0,0,t⟩ e) (.mix (Fin.last 10) t i) false := by
  let a:=Physical.terminal t i (c.val e)
  exact back_single c a small _ e _ false known rfl (actual_width _ _ _ a.fields rfl) (List.mem_singleton_self _)

theorem back_middle (c : TraceContext I K) (s : Fin 10) (pos : Position) (owner : Owner) (i : Fin 16) (tip child : Expr K)
    (leave : c.Checks tip (endpoint (.middle s) (domain pos owner) i (Fin.last middleShape.depth)) false)
    (desc : c.Checks child (.localTree s.succ (domain pos (owner.shift i)) 0 0) false) :
    c.Checks (.join ⟨4,s.castSucc,i,0,domain pos owner⟩ tip child) (.mix s.castSucc (domain pos owner) i) false := by
  let a:=Physical.middle s pos owner i (c.val tip) (c.val child)
  let f : Binary:=⟨4,s.castSucc,i,0,domain pos owner⟩
  have sh : decide f.short=false := rfl
  have wide :wideOutput a.query=true:=actual_width _ _ _ a.fields rfl
  have eq:=back_pair c a True.intro f tip child _ _ false false leave desc rfl (sh ▸ wide)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  exact eq

theorem even_children (index : Nat) (even : index%2=0) :
    2*(index/2)=index ∧ 2*(index/2)+1=index^^^1 := by
  rw [Nat.xor_one_of_even (Nat.even_iff.mpr even)];omega

theorem odd_children (index : Nat) (odd : index%2≠0) :
    2*(index/2)=index^^^1 ∧ 2*(index/2)+1=index := by
  rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega))];omega
end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.back_chain
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.back_middle
