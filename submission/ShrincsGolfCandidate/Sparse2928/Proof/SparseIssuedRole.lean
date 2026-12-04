import ShrincsGolfCandidate.Sparse2928.Proof.SparseIssuedBytes
namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame V3.SecCodec PublicVerify PublicSign
open _root_.Sparse2928.Digits
set_option maxHeartbeats 250000
set_option maxRecDepth 7500

def openingNodes {l : Fin 4} (o : Opening l) := List.ofFn o.values ++ List.ofFn o.path

theorem honest_nodes (h : Hash) (sk : SecretKey) (l : Fin 4) (t : Word) (i : Nat)
    (d : Fin (htL l)→Nat) (bound : i<2^htH l) :
    openingNodes (genuine h sk l t i d)=(run h (htTree sk l i t d)).2 := by
  rw [eval_htTree h sk l t i d bound]
  dsimp only [openingNodes,genuine,honestPath]
  exact congrArg (List.append _) (path_list _ zero (eval_merkle h 2 l t 0 (htH l) i _ bound).1)

def rowIssue (l : Fin 4) (t : Word) (i : Nat) (d : Fin (htL l)→Nat) : Issued :=
  ⟨l,t,i,fun j=>if small:j<htL l then d ⟨j,small⟩ else 0⟩

theorem rowIssue_reads (l : Fin 4) (t : Word) (i : Nat) (d : Fin (htL l)→Nat) (y : BitVec 256)
    (hit : readDigits l y=some d) : rowIssue l t i d=newIssued l t i y := by
  dsimp only [readDigits] at hit
  split at hit
  next=>cases Option.some.inj hit;rfl
  next=>cases hit

def recordTree (seen : V3.BlindCore.Record Site) (l : Fin 4) (t : Word) (i : Fin 4096)
    (d : Fin (htL l)→Nat) : Node129 × List Node129 :=
  (readSibling seen (nodePos l t 0 (htH l)),openingNodes (issuedOpening seen l t i d))

theorem issued_role (w : V3.SecPlanting.Words Site) (base : Hash) (sk : SecretKey)
    (hist : List Issued) (l : Fin 4) (t : Word) (i : Fin 4096) (bound : i.val<2^htH l)
    (d : Fin (htL l)→Nat) (seen : V3.BlindCore.Record Site)
    (known : ∀s,Visible (rowIssue l t i d::hist) s→seen s=some (lowTable w s)) :
    recordTree seen l t i d=run (plantRef (Frames.seed sk) w base) (htTree sk l i t d) := by
  let r:=rowIssue l t i d
  let h:=plantRef (Frames.seed sk) w base
  have member:r∈r::hist:=List.mem_cons_self ..
  have digits (j : Fin (htL l)) : r.remaining j.val=d j:=by simp [r,rowIssue,j.isLt]
  have body:=issued_bytes w base sk seen (r::hist) l t i bound r rfl rfl rfl member d digits known
  have sl : htH l<32 := (show ∀l : Fin 4,htH l<32 by decide) l
  have root : Visible (r::hist) (nodePos l t 0 (htH l)) := by
    rw [nodePos_small _ _ _ _ (by decide) sl]
    apply (merkle_visible ..).mpr
    refine Or.inr ⟨r,member,rfl,rfl,?_⟩
    have less:i.val<2^(htH l+1):=bound.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    change 0/2=i.val/2^(htH l+1)
    rw [Nat.div_eq_of_lt less]
  have eq : readSibling seen (nodePos l t 0 (htH l))=atNode w l t 0 (htH l) := by
    unfold readSibling atNode
    rw [known _ root,Option.getD_some]
    exact congrArg Frames.asWide (narrow_matched _ _ (low_answer _)).symm
  exact Prod.ext (eq.trans (tree_planted w base sk l t i d bound).symm)
    ((congrArg openingNodes body).trans (honest_nodes h sk l t i d bound))

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.issued_role
