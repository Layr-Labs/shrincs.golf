import ShrincsGolfCandidate.Caps2833.Forest.Decode
import ShrincsGolfCandidate.Caps2833.Signer.Ordered
import ShrincsGolfCandidate.Caps2833.Logical.Count

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Forest
open ShrincsGolf OracleComp OracleSpec Signer
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
noncomputable section

theorem node_blocks (pos tag a b : Nat) (m : Bool) : (nodeQuery pos tag a b m).blocks=1 := by cases m <;> rfl

theorem blocks_fold {α β : Type} (h : Hash) (xs : List α) (f : β → α → OracleComp HashSpec β)
    (fee : α → Nat) (s : β) (hf : ∀ a i, blocks h (f a i)=fee i) :
    blocks h (xs.foldlM f s) = (xs.map fee).sum := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => simp only [List.foldlM_cons,blocks_bind,hf,ih,List.map_cons,List.sum_cons]

theorem blocks_fold_fixed {α β : Type} (h : Hash) (xs : List α) (f : β → α → OracleComp HashSpec β)
    (fee : Nat) (s : β) (hf : ∀ a i, blocks h (f a i)=fee) :
    blocks h (xs.foldlM f s)=xs.length*fee := by
  rw [blocks_fold h xs f (fun _=>fee) s hf]; simp

theorem chain_blocks (h : Hash) (pos tag shift n node k : Nat) :
    blocks h (chainM ask pos tag shift n node k) = k := by
  induction k generalizing n node with
  | zero => rfl
  | succ k ih => simp only [chainM,blocks_bind,blocks_ask,node_blocks,ih];omega

theorem chainOpen_blocks (h : Hash) (pos tag shift n node : Nat) (save : Option (Nat×Nat)) :
    blocks h (chainOpen ask pos tag shift n node save) = n := by
  cases save with
  | none => simp only [chainOpen,blocks_bind,chain_blocks,blocks_pure,Nat.add_zero]
  | some v => obtain ⟨i,tap⟩:=v; simp only [chainOpen,blocks_bind,chain_blocks,blocks_pure,Nat.add_zero]; omega

def treeFee (route : Bool) (r : Nat) : Nat → Nat
 | 0 => 1+(if guarded r then (rowCaps route r)[rowDepth r]?.getD 0 else 0)
 | n+1 => 2*treeFee route r n+2*((rowCaps route r)[rowDepth r-(n+1)]?.getD 0)+1

theorem tree_blocks (h : Hash) (d : Decoded) (r : Fin 12) (ow : Nat) (next guards : Array Nat) (n i : Nat) :
    blocks h (treeM ask d r ow next guards n i) = treeFee d.route r n := by
  induction n generalizing i with
  | zero =>
    cases hg : guarded r <;> simp only [treeM,treeFee,hg,if_true,if_false,Bool.false_eq_true,blocks_bind,
      blocks_ask,node_blocks,blocks_pure,chainOpen_blocks,Nat.add_zero,Nat.zero_add] <;> omega
  | succ n ih =>
    simp only [treeM,treeFee,blocks_bind,blocks_ask,node_blocks,blocks_pure,chainOpen_blocks,ih,Nat.add_zero]
    omega

def privateFee (r : Nat) := if guarded r then (if r=5 then 8 else 4)*258 else 0
theorem guard_blocks (h : Hash) (sk : SecretKey) (d : Decoded) (r : Fin 12) :
    blocks h (guardTape ask sk d r)=privateFee r := by
  cases hg : guarded r
  · simp [guardTape,hg,privateFee]
  · simp only [guardTape,hg,privateFee,if_true,Bool.not_true,Bool.false_eq_true,if_false]
    rw [blocks_fold_fixed _ _ _ 258]
    · simp
    · intro a i; rw [blocks_bind,blocks_pure,Nat.add_zero,blocks_fold_fixed _ _ _ 1]
      · simp
      · intro v j; rw [blocks_bind,blocks_ask,blocks_pure,Nat.add_zero];rfl

theorem row_blocks (h : Hash) (sk : SecretKey) (d : Decoded) (s : Array Nat×Saved) (r : Fin 12) :
    blocks h (signRow ask sk d s r) = privateFee r + nOwners d r * treeFee d.route r (rowDepth r) := by
  simp only [signRow,blocks_bind,guard_blocks]
  rw [blocks_fold_fixed _ _ _ (treeFee d.route r (rowDepth r))]
  · rw [List.length_range]
  · intro a i; rw [blocks_bind,tree_blocks,blocks_pure,Nat.add_zero]

theorem top_blocks (h : Hash) (d : Decoded) (j : Nat) (v : Array Nat) (saved : Saved) (n : Nat) :
    blocks h (topBuild ask d j v saved n)=2^n-1 := by
  induction n generalizing j v saved with
  | zero => rfl
  | succ n ih =>
    simp only [topBuild,blocks_bind]
    rw [blocks_fold_fixed _ _ _ 1]
    · rw [List.length_range,Nat.mul_one]
      split
      · subst n; rfl
      · rw [ih,pow_succ]; have := Nat.two_pow_pos n;omega
    · intro a i; rw [blocks_bind,blocks_ask,node_blocks,blocks_pure,Nat.add_zero]

#print axioms row_blocks
#print axioms top_blocks
end
end ShrincsGolfCandidate.Caps2833.Forest
end

section

namespace ShrincsGolfCandidate.Caps2833.Forest
open ShrincsGolf OracleComp OracleSpec Signer
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def verifyLevelFee (route : Bool) (r : Fin 12) (digit : Nat → Nat) (j : Nat) : Nat :=
  let k := rowDepth r - 1 - j
  (rowCaps route r)[k]?.getD 0 + digit k + 1

def verifyRowFee (route : Bool) (r : Fin 12) (digit : Nat → Nat) : Nat :=
  (if guarded r then digit (rowDepth r) else 0) + 1 +
    ((List.range (rowDepth r)).map (verifyLevelFee route r digit)).sum

theorem verify_row_blocks (h : Hash) (d : Decoded) (op : Nat → Nat) (cur : Nat) (r : Fin 12) :
    blocks h (rowM ask d op cur r) = verifyRowFee d.route r (d.digits r) := by
  cases hg : guarded r <;> simp only [rowM,verifyRowFee,hg,if_true,if_false,Bool.false_eq_true,
    blocks_bind,blocks_pure,blocks_ask,node_blocks,chain_blocks,Nat.add_zero,Nat.zero_add]
  all_goals
    rw [blocks_fold h _ _ (verifyLevelFee d.route r (d.digits r)) _ (by
      intro a j
      simp only [blocks_bind,chain_blocks,blocks_ask,node_blocks,blocks_pure,Nat.add_zero,
        verifyLevelFee,Nat.add_assoc])] <;> omega

def publishedRowFee (route : Bool) (row : Nat) : Nat :=
  1 + Logical.Count.depth row + ((Logical.Count.shape route row).take (Logical.Count.depth row)).sum +
    Logical.Count.weight row

theorem verify_row_price (route : Bool) (r : Fin 12) (digit : Nat → Nat)
    (hd : ((List.range (rowCaps route r).length).map digit).sum = rowWeight r) :
    verifyRowFee route r digit = publishedRowFee route r := by
  fin_cases r <;> cases route <;>
    norm_num [rowCaps,rowWeight,verifyRowFee,verifyLevelFee,guarded,rowDepth,
      Logical.Count.depth,Logical.Count.shape,Logical.Count.weight,publishedRowFee,
      List.range_succ,List.sum_cons,List.sum_nil,List.take] at hd ⊢ <;> omega

theorem finish_blocks (h : Hash) (d : Decoded) (op : Nat → Nat) (cur j count : Nat) :
    blocks h (finishM ask d op j (j+count) cur count)=count := by
  induction count generalizing j cur with
  | zero => rfl
  | succ n ih =>
    simp only [finishM,blocks_bind,blocks_ask,node_blocks]
    cases n with
    | zero => simp [blocks_pure]
    | succ k =>
      have lvl : j+(k+1+1)-1-j=k+1 := by omega
      simp only [lvl,Nat.add_one_ne_zero,if_false]
      rw [show j+(k+1+1)=j+1+(k+1) by omega,ih];omega

theorem verify_blocks (h : Hash) (x : BitVec 256) (d : Decoded) (hit : decode x=some d)
    (op : Fin (52+d.route.toNat) → Nat) :
    1+blocks h (verifyM d op)=Logical.Count.forestVerify d.route := by
  have hr (a : Nat) (r : Fin 12) :
      blocks h (rowM ask d (openAt op) a r)=publishedRowFee d.route r := by
    rw [verify_row_blocks,verify_row_price _ _ _ (decoded_digits x d hit r).2]
  have totals (r : Bool) : 1+(((List.finRange 12).reverse.map (fun i : Fin 12=>publishedRowFee r i)).sum+
      (3+r.toNat))=Logical.Count.forestVerify r := by cases r <;> decide +kernel
  unfold verifyM verifyWith
  rw [blocks_bind,blocks_fold h _ _ (fun i : Fin 12=>publishedRowFee d.route i) _ hr]
  have hf (a : Nat) : blocks h (finishM ask d (openAt op) 0 (3+d.route.toNat) a (3+d.route.toNat))=3+d.route.toNat := by
    simpa only [Nat.zero_add] using finish_blocks h d (openAt op) a 0 (3+d.route.toNat)
  rw [hf]
  exact totals d.route

#print axioms verify_blocks
end
end ShrincsGolfCandidate.Caps2833.Forest
end
