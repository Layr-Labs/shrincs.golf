import ShrincsGolfCandidate.Caps2833.Forest.Fees
import ShrincsGolfCandidate.Caps2833.Forest.Properties
import ShrincsGolfCandidate.Caps2833.Signer.ForestEval

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833.Forest
open ShrincsGolf OracleComp OracleSpec Signer
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
noncomputable section
private theorem id_bind {α β : Type} (x : Id α) (f : α → Id β) : (x >>= f) = f x := rfl
private theorem id_pure {α : Type} (x : α) : (pure x : Id α) = x := rfl

theorem search_fee (h : Hash) (msg : Message) (initial j n : Nat) :
    blocks h (seekSalt ask msg initial j n)=
    (match seekSalt (m:=Id) h msg initial j n with | none => n | some (_,t,_)=>t-j) := by
  induction n generalizing j with
  | zero=>rfl
  | succ n ih =>
    simp only [seekSalt,blocks_bind,id_bind,eval_ask,blocks_ask,id_pure]
    change 1 + _ = _
    cases hd : decode (h (hmsgQuery (initial^^^j) msg)) with
    | some d => simp [hd,blocks_pure]
    | none =>
      rw [ih]
      cases he : seekSalt (m:=Id) h msg initial (j+1) n with
      | none => simp [he]; omega
      | some tup =>
        obtain ⟨salt,k,d⟩:=tup
        have ⟨_,i,lo,_,_,eq⟩:=seek_hit _ _ _ _ _ _ _ _ he
        simp [he];omega

def layerFee (r : Bool) (j : Fin 12) : Nat :=
  privateFee j + Logical.Count.owners r j * treeFee r j (rowDepth j)
def fixedFee (r : Bool) : Nat :=
  1 + ((List.finRange 12).reverse.map (layerFee r)).sum + (2^(3+r.toNat)-1)

theorem fixed_prices (r : Bool) : fixedFee r=Logical.Count.forestFixed r := by cases r <;> decide +kernel

theorem sign_blocks (h : Hash) (sk : SecretKey) (msg : Message) :
    blocks h (signM sk msg)=
      (match sign h sk msg with | none=>1+2^25 | some f=>Logical.Count.forestFixed f.decode.route+f.trials) := by
  have own (d : Decoded) (r : Fin 12) : nOwners d r=Logical.Count.owners d.route r.val := by
    unfold nOwners Logical.Count.owners Logical.Count.rootOwners;cases d.route <;> rfl
  have rowFee (d : Decoded) : blocks h ((List.finRange 12).reverse.foldlM (signRow ask sk d) (#[],[]))=
    (((List.finRange 12).reverse.map (layerFee d.route)).sum) :=
    blocks_fold h _ _ _ _ (fun s r=>by rw [row_blocks,own];rfl)
  unfold signM sign signWith
  simp only [blocks_bind,blocks_ask,eval_ask,id_bind,id_pure,Evaluation.eval_seek,search_fee]
  change 1+_=_
  cases hs : seekSalt (m:=Id) h msg (initialSalt (h (seedQuery sk msg))) 0 (2^25) with
  | none => simp [hs,blocks_pure]
  | some tup =>
    obtain ⟨salt,n,d⟩:=tup
    simp only [hs,Nat.sub_zero,blocks_bind,blocks_pure,rowFee,top_blocks,Nat.add_zero,←fixed_prices]
    unfold fixedFee;omega

#print axioms sign_blocks
end
end ShrincsGolfCandidate.Caps2833.Forest
