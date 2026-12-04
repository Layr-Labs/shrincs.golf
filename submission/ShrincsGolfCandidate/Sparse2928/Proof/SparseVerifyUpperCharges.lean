import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperFlight
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWorkDirect
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyCost
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperLoop
open ShrincsGolf OracleComp V3 Rv Requests PublicVerify KeygenCost SignCost QueryCost
open _root_.Sparse2928.Digits VerifyUpperGather VerifyUpperClimb
set_option maxRecDepth 16000
set_option maxHeartbeats 950000
attribute [local irreducible] Exact Cap All

private theorem success_cost (b:Bool) (p:Wire.Decoded) (l:Fin 4) (leaf:Nat) (tree lo hi:Word)
    (ok:wotsAccept l lo hi=true):Exact (weight b) (VerifyUpperBody.accepted p l leaf tree lo hi)
      (htTargetSum l+((if b then 6 else 1)+htH l)):=by
  have ht:(∑ j,extractDigit l lo hi j)=htTargetSum l:=by
    simp [wotsAccept] at ok;exact ok.2
  unfold VerifyUpperBody.accepted;rw [← ht]
  apply exact_bind (exact_gather _ _ _ _ (fun j=>walk_cost _ _ _ _ _ _ _ _ _))
  intro e
  apply exact_bind (packet _ (leafRate b) (by cases b <;> rfl))
  intro tip
  apply exact_bind (n:=htH l) (m:=0)
  · simpa only [List.map_const',List.length_finRange,List.sum_replicate,smul_eq_mul,Nat.mul_one] using
      exact_fold (weight b) (branch p l leaf tree) (fun _=>1) (fun a j=>VerifyCost.parent_cost b _ _ _ _ _ _ _) (List.finRange (htH l)) (Frames.asWide (loNode tip))
  · exact fun _=>exact_pure _ _

theorem round_cost (b:Bool) (h:Hash) (idx:Nat) (p:Wire.Decoded) (pos:Fin (2^36)) (l:Fin 4) (x:Node129):
    cost (weight b) h (upper p l (index pos l) x)=
      if (result (fun _=>h) idx p pos l x).isSome then rate b l else 1:=by
  let a:=h (query p pos l x)
  let lo:=a.extractLsb' 0 64
  let hi:=a.extractLsb' 64 64
  unfold upper
  rw [bind_cost,query_cost]
  change weight b (query p pos l x)+cost (weight b) h (if !wotsAccept l lo hi then pure none
    else VerifyUpperBody.accepted p l (leaf pos l).val (tree pos l) lo hi)=_
  have q:weight b (query p pos l x)=1:=by cases b <;> rfl
  rw [q]
  cases ok:wotsAccept l lo hi with
  | false=>
    have out:result (fun _=>h) idx p pos l x=none:=by unfold result;change (if wotsAccept l lo hi then _ else _)=_;rw [ok];rfl
    rw [out];rfl
  | true=>
    have out:result (fun _=>h) idx p pos l x=some (nextRoot (fun _=>h) idx p pos l a):=by
      unfold result;change (if wotsAccept l lo hi then _ else _)=_;rw [ok];rfl
    rw [out];simp only [Bool.not_true,Bool.false_eq_true,if_false,Option.isSome_some,if_true]
    rw [exact_cost h (success_cost b p l _ _ lo hi ok)];rfl

def used (b:Bool) (f:Flight):Nat:=if b then f.blocks else f.queries
private theorem none_cost (b:Bool) (h:Hash) (p:Wire.Decoded) (pos:Fin (2^36)) (ls:List (Fin 4)):
    cost (weight b) h (ls.foldlM (next p pos) none)=0:=by
  induction ls with
  | nil=>rfl
  | cons l ls ih=>rw [List.foldlM_cons,bind_cost];change 0+cost (weight b) h (ls.foldlM (next p pos) none)=0;omega

theorem fold_cost (b:Bool) (h:Hash) (p:Wire.Decoded) (pos:Fin (2^36)) (ls:List (Fin 4)) (idx:Nat) (x:Node129):
    cost (weight b) h (ls.foldlM (next p pos) (some x))=used b (flight (fun _=>h) p pos ls idx x):=by
  induction ls generalizing idx x with
  | nil=>cases b <;> rfl
  | cons l ls ih=>
    rw [List.foldlM_cons,bind_cost,show next p pos (some x) l=upper p l (index pos l) x from rfl,
      round_cost b h idx,eval_round h idx,flight]
    cases ok:result (fun _=>h) idx p pos l x with
    | none=>rw [none_cost];cases b <;> rfl
    | some y=>rw [ih (idx+rate false l)];cases b <;> rfl

end ShrincsGolfCandidate.Sparse2928.VerifyUpperLoop
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperLoop.fold_cost
