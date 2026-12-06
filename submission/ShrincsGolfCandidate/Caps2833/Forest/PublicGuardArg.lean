import ShrincsGolfCandidate.Caps2833.Forest.PublicCheckedEdge
import ShrincsGolfCandidate.Caps2833.Forest.PublicReadTerm
import ShrincsGolfCandidate.Caps2833.Signer.ActiveSites

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address Blind PacketWords F5Caps2833.OracleSites F5Caps2833.PublicOracle F5Caps2833.PacketLaw
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
noncomputable section

private def chunks {A:Type} (v:Nat→Nat→A) (n b:Nat):Array A:=
  (List.range n).foldl (fun tape g=>(List.range b).foldl (fun acc j=>acc.push (v g j)) tape) #[]

private theorem pushRow {A:Type} (v:Nat→A) (a:Array A) (n:Nat):
    (List.range n).foldl (fun acc j=>acc.push (v j)) a = a++rawRow v n:=by
  induction n with
  | zero=>simp [rawRow]
  | succ n ih=>simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,raw_succ,Array.append_push]

private theorem chunks_succ {A:Type} (v:Nat→Nat→A) (n b:Nat):chunks v (n+1) b=chunks v n b++rawRow (v n) b:=by
  unfold chunks
  rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,pushRow]

private theorem chunks_size {A:Type} (v:Nat→Nat→A) (n b:Nat):(chunks v n b).size=n*b:=by
  induction n with
  | zero=>simp [chunks]
  | succ n ih=>rw [chunks_succ,Array.size_append,raw_size,ih,Nat.succ_mul]

private theorem chunks_get {A:Type} (v:Nat→Nat→A) (n b g i:Nat) (hg:g<n) (hi:i<b):
    (chunks v n b)[g*b+i]?=some (v g i):=by
  induction n with
  | zero=>omega
  | succ n ih=>
    rw [chunks_succ]
    by_cases last:g=n
    · subst g
      rw [Array.getElem?_append_right (by rw [chunks_size];omega),chunks_size,Nat.add_sub_cancel_left,raw_read _ _ _ hi]
    · have before:(g+1)*b≤n*b:=Nat.mul_le_mul_right _ (by omega)
      rw [Array.getElem?_append_left (by rw [chunks_size];rw [Nat.succ_mul] at before;omega)]
      exact ih (by omega)

private theorem guard_reaches (d:Decoded) (r:Fin 12) (on:guarded r=true) (g j:Nat)
    (range:g<(if r.val=5 then 8 else 4)) (inside:j<512):∃p,Reaches p ⟨0,512,j⟩ (guardQ d r g):=by
  have yes:r.val=5 ∨ r.val=11:=by simpa only [guarded,decide_eq_true_eq] using on
  have choice:r.val=5 ∧ g<8 ∨ r.val=11 ∧ g<4:=by rcases yes with h|h <;>simp [h] at range <;>tauto
  obtain ⟨P,full,addresses⟩:=Signer.PrivateSites.guard_grouping d r g choice
  have sz:group (shape P)=512:=by rw [full];rfl
  refine ⟨P,sz,by simpa only [sz] using inside,?_⟩
  intro sk k
  have equal:PacketWords.pointAt P k=Signer.PrivateSites.pointAt P k:=by rcases P with _|((_|⟨⟩)|(_|⟨⟩)) <;>rfl
  rw [equal];exact addresses sk k

theorem guard_arg (p:Position) (r:Fin 12) (o i:Nat) (on:guarded r=true)
    (ho:o<nOwners (canonical p) r) (hi:i<2^rowDepth r):
    ∃a,term (.guard p r (o*2^rowDepth r+i))=.seed a:=by
  classical
  let k:=o*2^rowDepth r+i
  have yes:r.val=5 ∨ r.val=11:=by simpa only [guarded,decide_eq_true_eq] using on
  have bound:k/512<(if r.val=5 then 8 else 4):=by
    rcases yes with h|h <;>simp [k,h,nOwners,rowDepth] at ho hi ⊢ <;>omega
  let d:=canonical p
  have j:k%512<512:=Nat.mod_lt _ (by decide)
  have ex:=guard_reaches d r on (k/512) (k%512) bound j
  have val:=chunks_get (guardWord d r) (if r.val=5 then 8 else 4) 512 (k/512) (k%512) bound j
  rw [show k/512*512+k%512=k by omega] at val
  have args:guardArgs d r=chunks (guardWord d r) (if r.val=5 then 8 else 4) 512:=by simp only [guardArgs,on,Bool.not_true,Bool.false_eq_true,if_false];rfl
  change ∃a,((guardArgs d r)[k]?).getD .zero=.seed a
  rw [args,val]
  exact ⟨_,dif_pos ex⟩
#print axioms guard_arg
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
