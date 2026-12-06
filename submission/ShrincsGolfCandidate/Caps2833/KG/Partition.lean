import ShrincsGolfCandidate.Caps2833.Signer.Ordered
import ShrincsGolfCandidate.Caps2833.PacketModel

set_option Elab.async false
noncomputable section
namespace ShrincsGolfCandidate.Caps2833.KG.Partition
open ShrincsGolf OracleComp OracleSpec Signer
set_option autoImplicit false
set_option maxHeartbeats 320000

/-- Split the free oracle computation itself at a physical packet boundary. -/
theorem batch_append {α : Type} (f : Nat→OracleComp HashSpec α) (m n i : Nat) :
  batch f (m+n) i = (do
    let a←batch f m i
    let b←batch f n (i+m)
    pure (a++b)) :=by
  induction m generalizing i with
  | zero=>simp [batch]
  | succ m ih=>
    rw [Nat.succ_add]
    simp only [batch,bind_assoc,pure_bind,List.cons_append]
    apply congrArg (fun k=>f i >>= k)
    funext a
    rw [ih (i+1)]
    simp only [bind_assoc,pure_bind,List.cons_append,Nat.add_assoc,Nat.succ_add,Nat.add_succ]

/-- Sizes are in the exact physical sequence from KG tree, including tables of different sizes. -/
def groups : List Nat := [512,512,512,512,512,44,512,512,512,512,512,512,512,296]
def width (g : Nat) := PacketModel.lowWords g+PacketModel.highWords g

def combined {α : Type} (f : Nat→OracleComp HashSpec α) : List Nat→Nat→OracleComp HashSpec (List α)
| [],_=>pure []
| g::rest,i=>do
  let first←batch f (width g) i
  let others←combined f rest (i+width g)
  pure (first++others)

theorem combine {α : Type} (f : Nat→OracleComp HashSpec α) (sizes : List Nat) (i : Nat) :
  combined f sizes i=batch f ((sizes.map width).sum) i :=by
  induction sizes generalizing i with
  | nil=>rfl
  | cons g rest ih=>simp only [combined,List.map_cons,List.sum_cons,ih,batch_append f (width g)]

theorem keygen (sk : SecretKey) : combined (fun i=>ask (Logical.privateQuery sk 45 3 0 i)) groups 0=
    batch (fun i=>ask (Logical.privateQuery sk 45 3 0 i)) 3270 0 :=by
  rw [combine];rfl

#print axioms keygen
end ShrincsGolfCandidate.Caps2833.KG.Partition
