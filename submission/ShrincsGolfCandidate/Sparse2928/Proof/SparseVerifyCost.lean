import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenCost

open Sparse2928.Digits
namespace ShrincsGolfCandidate.Sparse2928.VerifyCost
open ShrincsGolf OracleComp V3.Requests PublicVerify QueryCost KeygenCost
set_option maxHeartbeats 800000
set_option maxRecDepth 16000
attribute [local irreducible] Exact Cap All

theorem parent_cost (b : Bool) (kind layer ix level : Nat) (addr : BitVec 64) (own sib : Node129) :
    Exact (weight b) (parent kind layer ix level addr own sib) 1 := by
  unfold parent; dsimp only
  exact exact_bind (m:=0) (packet _ 1 (by cases b <;> rfl)) fun _ => exact_pure _ _

def rowRate (shape : GuardShape) := shape.weight+1+(∑ j : Fin shape.depth, (shape.caps j.castSucc+1))

theorem row_cost {shape : GuardShape} (b : Bool) (s : Fin 11) (r : OpenRow shape)
    (nodes : Fin (shape.depth+1)→Node129) (child : Option Node129) :
    Exact (weight b) (row s r nodes child) (rowRate shape) := by
  let rate := fun j : Fin shape.depth => shape.caps j.castSucc + (r.word.val j.castSucc + 1)
  let cap := shape.caps (Fin.last shape.depth)
  let e := r.word.val (Fin.last shape.depth)
  have budget : rowRate shape=e+(1+(((List.finRange shape.depth).reverse.map rate).sum)) := by
    have sum := r.word.property.2
    rw [Fin.sum_univ_castSucc] at sum
    simp only [List.map_reverse,List.sum_reverse,← Fin.sum_univ_def,rate,
      Finset.sum_add_distrib] at *
    unfold rowRate e
    rw [Finset.sum_add_distrib];omega
  rw [budget];unfold row;dsimp only
  apply exact_bind (walk_cost _ _ _ _ _ _ _ _ _)
  intro tip
  apply exact_bind (packet _ 1 (by cases child <;> cases b <;> rfl))
  intro y
  apply exact_fold
  intro cur j
  apply exact_bind (walk_cost _ _ _ _ _ _ _ _ _)
  intro left
  exact exact_bind (walk_cost _ _ _ _ _ _ _ _ _) fun sibling => parent_cost _ _ _ _ _ _ _ _

theorem forest_cost (b : Bool) (t : SampleTape.Fields) (p : Wire.Decoded) :
    Exact (weight b) (forest t p) 457 := by
  have ar : 457=rowRate terminalShape+((((List.finRange 10).reverse.map fun _ => rowRate middleShape).sum)+
    ((List.finRange 6).map (fun _ => 1)).sum) := by decide
  unfold forest;rw [ar]
  apply exact_bind (row_cost _ _ _ _ _)
  intro root
  apply exact_bind (exact_fold _ _ _ (fun cur s => row_cost _ _ _ _ _) _ _)
  intro r
  exact exact_fold _ _ _ (fun cur j => parent_cost _ _ _ _ _ _ _ _) _ _

def htRate (b : Bool) (l : Fin 4) := 1+(htTargetSum l+(leafRate b+htH l))

theorem upper_cap (b : Bool) (p : Wire.Decoded) (l : Fin 4) (treeIndex : Nat) (cur : Node129) :
    Cap (weight b) (upper p l treeIndex cur) (htRate b l) := by
  unfold upper htRate;dsimp only
  apply cap_bind (cap_of_exact (packet _ 1 (by cases b <;> rfl)))
  intro y
  split
  next reject => exact raise (cap_of_exact (exact_pure _ _)) (Nat.zero_le _)
  next accept =>
    have target : (∑ j, extractDigit l (y.extractLsb' 0 64) (y.extractLsb' 64 64) j)=htTargetSum l := by
      simp [wotsAccept] at accept
      exact accept.2
    rw [← target]
    apply cap_of_exact
    apply exact_bind (exact_gather _ _ _ _ (fun j => walk_cost _ _ _ _ _ _ _ _ _))
    intro ends
    apply exact_bind (packet _ (leafRate b) (by cases b <;> rfl))
    intro tip
    apply exact_bind (n:=htH l) (m:=0)
    · simpa only [List.map_const',List.length_finRange,List.sum_replicate,smul_eq_mul,Nat.mul_one] using
        exact_fold (weight b) (fun (x : Node129) (j : Fin (htH l)) => parent 2 l.val
          ((treeIndex%2^htH l)/2^j.val) j.val (BitVec.ofNat 64 (treeIndex/2^htH l)) x
          (p.nodes ⟨htStart l+htL l+j.val,by have := htEnd l;omega⟩)) (fun _ => 1)
          (fun x j => parent_cost _ _ _ _ _ _ _ _) (List.finRange (htH l)) (Frames.asWide (loNode tip))
    · exact fun _ => exact_pure _ _

theorem full_cap (b : Bool) (m : Message) (pk : PublicKey) (w : Wire.Signature) :
    Cap (weight b) (verify m pk w) (1+(457+((List.finRange 4).map (htRate b)).sum)) := by
  unfold verify
  cases wp : Wire.decodeNodes w with
  | none => exact raise (cap_of_exact (exact_pure _ _)) (Nat.zero_le _)
  | some p =>
    unfold verifyDecoded
    apply cap_bind (cap_of_exact (packet _ 1 (by cases b <;> rfl)))
    intro y
    cases e : SampleTape.decode y with
    | none => exact raise (cap_of_exact (exact_pure _ _)) (Nat.zero_le _)
    | some t =>
      apply cap_bind (cap_of_exact (forest_cost b t p))
      intro r
      rw [← Nat.add_zero (((List.finRange 4).map (htRate b)).sum)]
      apply cap_bind (cap_fold _ _ _ (fun state l => ?_) _ _)
      · exact fun _ => cap_of_exact (exact_pure _ _)
      · cases state with
        | none => exact raise (cap_of_exact (exact_pure _ _)) (Nat.zero_le _)
        | some root => exact upper_cap _ _ _ _ _

theorem compressions (m : Message) (pk : PublicKey) (w : Wire.Signature) :
    Cap (weight true) (verify m pk w) 2400 := full_cap true m pk w

theorem calls (m : Message) (pk : PublicKey) (w : Wire.Signature) :
    Cap (weight false) (verify m pk w) 2380 := full_cap false m pk w

end ShrincsGolfCandidate.Sparse2928.VerifyCost
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyCost.compressions
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyCost.calls
