import ShrincsGolfCandidate.Sparse2928.Proof.SparseMerkleReplay
import ShrincsGolfCandidate.Sparse2928.Proof.SparsePublicSign
namespace ShrincsGolfCandidate.Sparse2928.PublicSign
open ShrincsGolf OracleComp V3.Requests PublicVerify
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

theorem fold_run {α β : Type} (h : Hash) (f : α→β→M α) (xs : List β) (init : α) :
    run h (xs.foldlM f init)=xs.foldl (fun a b=>run h (f a b)) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons a t ih => simpa only [run,List.foldlM_cons,List.foldl_cons,evalWithAnswerFn_bind] using ih (run h (f init a))

def stages {d : Nat} (n : Nat) (hn : n≤d) : List (Fin d) :=
  (List.finRange n).reverse.map (fun j=>⟨j.val,by omega⟩)

theorem stages_succ {d n : Nat} (hn : n+1≤d) : stages (n+1) hn = ⟨n,by omega⟩::stages n (by omega) := by
  unfold stages
  rw [List.finRange_succ_last]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.map_cons,List.singleton_append,←List.map_reverse,List.map_map]
  rfl

theorem stages_all (d : Nat) : stages d (le_refl d)=(List.finRange d).reverse := by
  unfold stages
  exact List.map_id _

def address {g : GuardShape} (r : OpenRow g) (who : Nat) := BitVec.ofNat 64 (r.pos.val+2^48*who)

def rowIndex {g : GuardShape} (r : OpenRow g) (n : Nat) := r.edge.val/2^(g.depth-n)

theorem row_index_lt {g : GuardShape} (r : OpenRow g) (n : Nat) (hn : n≤g.depth) : rowIndex r n<2^n := by
  apply Nat.div_lt_of_lt_mul
  rw [←pow_add, Nat.sub_add_cancel hn]
  exact r.edge.isLt

theorem row_index_next {g : GuardShape} (r : OpenRow g) (n : Nat) (hn : n<g.depth) :
    rowIndex r (n+1)/2=rowIndex r n := by
  unfold rowIndex; rw [Nat.div_div_eq_div_mul,←pow_succ,show g.depth-(n+1)+1=g.depth-n by omega]

theorem xor_bound {i n : Nat} (h : i<2^(n+1)) : (i^^^1)<2^(n+1) := by
  rw [pow_succ] at *
  by_cases b:i%2=0
  · rw [Nat.xor_one_of_even (Nat.even_iff.mpr b)];omega
  · rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega))];omega

def guardCheck {g : GuardShape} (s : Fin 11) (r : OpenRow g) (who : Nat) (j : Fin g.depth)
    (cur opening : Label) : M Label := do
  let i := rowIndex r (j.val+1)
  let c := g.caps j.castSucc
  let v := r.word.val j.castSucc
  let a := address r who
  let x ← walk 3 s.val i j.val a 0 cur c
  let y ← walk 3 s.val (i^^^1) j.val a (c-v) opening v
  parent 5 s.val i j.val a x y

theorem guard_checked {g : GuardShape} (h : Hash) (s : Fin 11) (r : OpenRow g) (who : Nat)
    (j : Fin g.depth) (acc : Table × List Label) :
    let out := run h (guardLevel s r who acc j)
    ∃ opening, out.2=opening::acc.2 ∧
      run h (guardCheck s r who j (acc.1 (rowIndex r (j.val+1))) opening) = out.1 (rowIndex r j.val) := by
  let i:=rowIndex r (j.val+1)
  let a:=address r who
  let c:=g.caps j.castSucc
  let v:=r.word.val j.castSucc
  let tip (k : Nat) := Frames.walk h 3 s.val k j.val a 0 (acc.1 k) c
  let op (k : Nat) := Frames.walk h 3 s.val k j.val a 0 (acc.1 k) (c-v)
  let bound:=2^(j.val+1)
  let ends := fun k : Fin bound => (tip k.val,op k.val)
  let tips := extend zero (fun k => (ends k).1)
  let opens := extend zero (fun k => (ends k).2)
  let vals := fun k : Fin (2^j.val)=>run h (parent 5 s.val (2*k.val) j.val a (tips (2*k.val)) (tips (2*k.val+1)))
  have si : i<bound := row_index_lt r (j.val+1) j.isLt
  have sx : (i^^^1)<bound := xor_bound si
  have ri : r.edge.val / 2^(g.depth-1-j.val)=i := by
    dsimp [i,rowIndex];rw [show g.depth-1-j.val = g.depth-(j.val+1) by omega]
  have out : run h (guardLevel s r who acc j) =
      (extend zero vals,opens (i^^^1)::acc.2) := by
    simp only [run,guardLevel,evalWithAnswerFn_bind,PublicKeygen.eval_gather,evalWithAnswerFn_pure,eval_expose,ri]
    rfl
  rw [out]
  refine ⟨opens (i^^^1),rfl,?_⟩
  have ex : opens (i^^^1)=op (i^^^1) := dif_pos sx
  have ti : tips i=tip i := dif_pos si
  have tx : tips (i^^^1)=tip (i^^^1) := dif_pos sx
  have ry : rowIndex r j.val<2^j.val := row_index_lt r j.val (Nat.le_of_lt j.isLt)
  have iy : i/2 = rowIndex r j.val := row_index_next r j.val j.isLt
  have rem : v≤c := r.word.property.1 j.castSucc
  have walkop : Frames.walk h 3 s.val (i^^^1) j.val a (c-v) (op (i^^^1)) v=tip (i^^^1) := by
    simpa only [Nat.zero_add,Nat.sub_add_cancel rem,tip,op] using Frames.walk_add h 3 s.val (i^^^1) j.val a (acc.1 (i^^^1)) 0 (c-v) v
  change run h (guardCheck s r who j (acc.1 i) (opens (i^^^1))) = extend zero vals (rowIndex r j.val)
  rw [show extend zero vals (rowIndex r j.val)=vals ⟨rowIndex r j.val,ry⟩ from dif_pos ry,ex]
  simp only [run,guardCheck,evalWithAnswerFn_bind,eval_walk]
  change run h (parent 5 s.val i j.val a (tip i) (Frames.walk h 3 s.val (i^^^1) j.val a (c-v) (op (i^^^1)) v)) = _
  rw [walkop,←ti,←tx,parent_pair,iy]

end ShrincsGolfCandidate.Sparse2928.PublicSign
