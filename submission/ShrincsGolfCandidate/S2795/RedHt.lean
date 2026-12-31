import ShrincsGolfCandidate.S2795.RedFts
import ShrincsGolfCandidate.S2795.WotsProof
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Red
open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
abbrev Ctrs : Type := WotsLeaf → Nat
def signedCall (v : CircuitVals) (sc : Ctrs) (w : WotsLeaf) : Query := wotsQuery w (sc w) (msgPair v w).1 (msgPair v w).2
structure IsWotsStrike (h : Hash) (v : CircuitVals) (sw : Words) (sc : Ctrs) (Q : Query → Prop) (w : WotsLeaf) (ctr : Nat) (m : Node × Node) : Prop where
  call : Q (wotsQuery w ctr m.1 m.2)
  other : wotsQuery w ctr m.1 m.2 ≠ signedCall v sc w
  hit : ∃ ds, sw w = some ds ∧ decodeHWotsTarget w.l.val (auth0CarryOf v w) (h (wotsQuery w ctr m.1 m.2)) = some ds
def Strike (h : Hash) (v : CircuitVals) (sd : List GoodDigest) (sw : Words) (sc : Ctrs) (Q : Query → Prop) : Prop :=
  (∃ s xs, IsStrike h v sd sw Q s xs) ∨ ∃ w ctr m, IsWotsStrike h v sw sc Q w ctr m
theorem within_seqM {h : Hash} {Q : Query → Prop} {α : Type} {f : Nat → OracleComp HashSpec α} : ∀ {n i : Nat},
    Within h Q (seqM f n i) → ∀ j < n, Within h Q (f (i + j))
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | n + 1, i, hw, j, hj => by
    rw [seqM, within_bind, within_bind] at hw
    rcases j with _ | j
    · exact hw.1
    · have := within_seqM hw.2.1 j (by omega)
      rwa [show i + 1 + j = i + (j + 1) by omega] at this
section
variable {h : Hash} {v : CircuitVals} {sd : List GoodDigest} {sw : Words} {sc : Ctrs} {Q : Query → Prop}
def leafEndsM (l tree lf : Nat) (ds : List Nat) (x : Nat → Node) : OracleComp HashSpec (List Node) :=
  seqM (fun c => htChainM l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) (x c)) (htL l) 0
def HtEq (v : CircuitVals) (l : Fin 4) (tree : TreeN l.val) (k i : Nat) (x : Node) : Prop := ∃ hk hi, x = labelNode v (.inr (htNode l tree k i hk hi))
def RawOk (v : CircuitVals) (l : Fin 4) (tree : TreeN l.val) (k i : Nat) (a : BitVec 256) : Prop :=
  ∃ (hk : k < htHeight l.val) (hi : i < htCalls l.val k), matchesSite v (.htH l tree ⟨k, hk⟩ ⟨i, hi⟩) a
end
end ShrincsGolfCandidate.S2795.Red
