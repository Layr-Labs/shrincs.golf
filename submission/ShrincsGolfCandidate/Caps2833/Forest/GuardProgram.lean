import ShrincsGolfCandidate.Caps2833.Signer.Ordered
import ShrincsGolfCandidate.Caps2833.Signer.PrivateSites

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardFill
open ShrincsGolf Signer OracleComp OracleSpec PacketModel F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

abbrev requests (sk:SecretKey) (l tree g:Nat) :=batch (fun i=>ask (Logical.privateQuery sk 46 l tree i)) 258 (258*g)

def tapeWord (xs:List (BitVec 256)) (k:Nat):BitVec 256:=xs[k]?.getD 0

def groupValues (xs:List (BitVec 256)):Array Nat:=((List.range 512).map (node 512 (tapeWord xs))).toArray

def issue (sk:SecretKey) (d:Decoded) (r:Fin 12) (acc:Array Nat) (g:Nat) : OracleComp HashSpec (Array Nat):=do
  let xs ← requests sk r.val (flat d.position) g
  return acc ++ groupValues xs

private theorem receive {α:Type} (f:Nat→OracleComp HashSpec α) (base n j:Nat) (acc:Array α):
    (List.range' j n).foldlM (fun (vs:Array α) (k:Nat)=>do let x←f (base+k);return vs.push x) acc =
    (do let xs←batch f n (base+j);return acc ++ xs.toArray) :=by
  induction n generalizing j acc with
  | zero=>simp [batch]
  | succ n ih=>
    rw [List.range'_succ,List.foldlM_cons]
    simp only [batch,bind_assoc,pure_bind,ih,Nat.add_assoc]
    congr 1;funext x;congr 1;funext xs
    simp

private theorem pushes {α:Type} (f:Nat→α) (ks:List Nat) (acc:Array α) :
    ks.foldl (fun (a:Array α) j=>a.push (f j)) acc=acc++(ks.map f).toArray:=by
  induction ks generalizing acc with
  | nil=>simp
  | cons k ks ih=>simp [ih]

private theorem collected (sk:SecretKey)(row tree start count:Nat) :
    (List.range count).foldlM (fun (vs:Array (BitVec 256)) j => do
      let x ← ask (Forest.privateQuery sk tree row (start+j)); pure (vs.push x)) #[] =
    (do let xs ← batch (fun i=>ask (Logical.privateQuery sk 46 row tree i)) count start;return xs.toArray) :=by
  rw [List.range_eq_range',receive (fun i=>ask (Forest.privateQuery sk tree row i)) start count 0, Nat.add_zero]
  have fq:(fun i=>ask (Forest.privateQuery sk tree row i))=(fun i=>ask (Logical.privateQuery sk 46 row tree i)):=
    funext (fun i=>congrArg (fun q : Query => ask q) (PrivateSites.guard_frame _ _ _ _))
  simp only [fq,Array.empty_append]

private theorem segment (askWord:OracleComp HashSpec (List (BitVec 256))) (pull:OracleComp HashSpec (Array (BitVec 256)))
    (eq:pull=(do let xs←askWord;return xs.toArray)) (pool:Array Nat) (count:Nat)
    (values:(Nat→BitVec 256)→Nat→Nat) :
    (do let a←pull;return (List.range count).foldl (fun (acc:Array Nat) j=>acc.push (values (fun i=>a[i]?.getD 0) j)) pool) =
    (do let xs←askWord;return pool++((List.range count).map (values (tapeWord xs))).toArray):=by
  rw [eq];simp only [bind_assoc,pure_bind,pushes,List.getElem?_toArray]
  rfl

theorem program (sk:SecretKey) (d:Decoded) (r:Fin 12) (on:guarded r=true):
    guardTape (m:=OracleComp HashSpec) (fun q=>HashSpec.query q) sk d r=
      (List.range' 0 (if r.val=5 then 8 else 4)).foldlM (issue sk d r) #[] :=by
  have sub (acc:Array Nat) (g:Nat):=segment (requests sk r.val (flat d.position) g) _
    (collected sk r.val (flat d.position) (258*g) 258) acc 512 (fun ans j=>node 512 ans j)
  unfold guardTape
  simp only [on,Bool.not_true,Bool.false_eq_true,if_false]
  rw [←List.range_eq_range']
  exact congrArg (fun f=>(List.range (if r.val=5 then 8 else 4)).foldlM f #[]) (funext fun acc=>funext fun g=>sub acc g)

@[simp] theorem group_size (xs:List (BitVec 256)):(groupValues xs).size=512:=by simp [groupValues]
private theorem series_get (f:Nat→Nat) (n i:Nat) (hi:i<n):((((List.range n).map f).toArray)[i]?).getD 0=f i:=by simp [hi]

theorem group_get (xs:List (BitVec 256)) (j:Nat) (hj:j<512) :
    ((groupValues xs)[j]?).getD 0=node 512 (tapeWord xs) j:=series_get _ 512 j hj
#print axioms program
end ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardFill
