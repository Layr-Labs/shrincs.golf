import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointEagerCells
namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist JointSecurity V3 V3.Requests V3.BlindCore
open UpperSecurity (WordThreat)
open WordSecurity (trace eager eagerTrace rate tag4count)
open scoped ENNReal
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] witnessed SecTransfer.footprint live normalTurn WordThreat hybrid splitHash jointLow jointHigh SparseSignedCache.signedHash
attribute [local instance] Classical.propDecidable

/-- A finite enclosure selected before drawing the secret, the circuit labels or
    the ordinary hash. It includes charged addresses reached only through cache hits. -/
noncomputable def wordFootprint (a : Adversary Images.sizes) (Q : Nat) : Finset Query := by
  classical
  exact Finset.univ.biUnion (fun u : UpperWords=>Finset.univ.biUnion (fun l : LowerWords=>
    SecTransfer.footprint (witnessed (jointLow l u) (jointHigh l u) a Q)))

private theorem unions_cover {L U : Type} [Fintype L] [Fintype U] (f : L→U→Finset Query)
    (l : L) (u : U) : f l u⊆Finset.univ.biUnion (fun y:U=>Finset.univ.biUnion (fun x:L=>f x y)) := by
  exact (Finset.subset_biUnion_of_mem (fun x:L=>f x u) (Finset.mem_univ l)).trans
    (Finset.subset_biUnion_of_mem (fun y:U=>Finset.univ.biUnion (fun x:L=>f x y)) (Finset.mem_univ u))

theorem word_inside (a : Adversary Images.sizes) (Q : Nat) (l : LowerWords) (u : UpperWords) :
    SecTransfer.footprint (witnessed (jointLow l u) (jointHigh l u) a Q) ⊆ wordFootprint a Q :=
  unions_cover (fun (x:LowerWords) (y:UpperWords)=>SecTransfer.footprint (witnessed (jointLow x y) (jointHigh x y) a Q)) l u

theorem normal_word (E : Finset Query) (a : Adversary Images.sizes) (Q : Nat) (l : LowerWords) (u : UpperWords)
    (sk : SecretKey) (digest : Hash) (covered : wordFootprint a Q⊆E) :
    let turn:=normalTurn E (jointLow l u) (jointHigh l u) a Q
    Pr[fun z=>∃q∈liveCredit z.2,WordThreat (hybrid (Frames.seed sk) l u
      (SparseSignedCache.signedHash (splitHash sk z.1 digest) sk z.2.1.state.1)) sk q | turn]≤
      expectedValue turn (fun z=>(tag4count (liveCredit z.2):ENNReal)*risk) := by
  classical
  intro turn
  let g:=jointLow l u
  let hi:=jointHigh l u
  let test : Hash→Query→Prop:=fun h q=>WordThreat (splitHash sk (hybrid (Frames.seed sk) l u h) digest) sk q
  have prices:=JointWord.transformed_price (fun h=>splitHash sk (hybrid (Frames.seed sk) l u h) digest) (JointWord.ordinary_honors sk l u digest) sk
  have cover (z:Hash×Both GameValue)
      (mark : ∃q∈liveCredit z.2,WordThreat (hybrid (Frames.seed sk) l u
        (SparseSignedCache.signedHash (splitHash sk z.1 digest) sk z.2.1.state.1)) sk q) :
      ∃q∈liveCredit z.2,test z.1 q := by
    obtain ⟨q,mem,hit⟩:=mark
    exact ⟨q,mem,(JointWord.installed_word sk l u z.1 digest z.2.1.state.1 q).mp hit⟩
  have bound : Pr[fun z=>∃q∈liveCredit z.2,test z.1 q | turn]≤
      expectedValue turn (fun z=>((liveCredit z.2).map rate).sum) :=
    registered_cells E g hi a Q test rate prices (Finset.Subset.trans (word_inside a Q l u) covered)
  have equalFees : (fun z:Hash×Both GameValue=>((liveCredit z.2).map rate).sum)=
      (fun z=>(tag4count (liveCredit z.2):ENNReal)*risk) := funext (fun z=>WordSecurity.by_tag _)
  rw [equalFees] at bound
  exact (probEvent_mono (mx:=turn) (fun z _=>cover z)).trans bound

end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.normal_word
