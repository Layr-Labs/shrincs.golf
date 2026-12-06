import ShrincsGolfCandidate.Caps2833.Forest.Root

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

def admissible (rank : Location→Nat) (a : Location) (n : Node) : Prop :=
  headerSite n.tag (flat n.p)=a ∧ n.x.before rank a=true ∧ n.y.before rank a=true
instance (rank : Location→Nat) (a : Location) (n : Node) : Decidable (admissible rank a n) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))
def filterNode (rank : Location→Nat) (a : Location) : Option Node → Option Node
  | none=>none
  | some n=>if admissible rank a n then some n else none

def checkedNode (rank : Location→Nat) (a : Location) := filterNode rank a (candidate a)
def requestFor (rank : Location→Nat) (z : Guards) (g : Location→BitVec 256)
    (a : Location) : Option Query := (checkedNode rank a).map (Node.query z g)

theorem filter_valid (rank : Location→Nat) (a : Location) (nodes : Option Node) (n : Node)
    (ok : filterNode rank a nodes=some n) : admissible rank a n := by
  cases nodes with
  | none=>contradiction
  | some v=>
    change (if admissible rank a v then some v else none)=some n at ok
    split at ok
    next yes=>exact Option.some.inj ok ▸ yes
    next no=>contradiction

theorem checked (rank : Location→Nat) (a : Location) (n : Node) (ok : checkedNode rank a=some n) :
    headerSite n.tag (flat n.p)=a ∧ n.x.before rank a=true ∧ n.y.before rank a=true :=
  filter_valid rank a (candidate a) n ok

#print axioms checked
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
