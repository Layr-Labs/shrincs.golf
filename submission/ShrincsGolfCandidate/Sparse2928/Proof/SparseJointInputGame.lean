import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointInputPlay
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointInputMove
namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec V3 V3.Requests V3.BlindCore V3.SparseBlindGame JointSecurity

theorem input_game (g:Table Site)(hi:HighTable Site)(h:Hash)(a:Adversary Images.sizes)(Q:Nat)(z:_)
    (ran:z∈support (priced g h (jointGame a hi Q) SparseAdvance.initial)):
    invoice z ≤ totalFee z.1.1.2.credit:=
  input_game_of g hi h (input_move g hi h) a Q z ran

end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.input_game
