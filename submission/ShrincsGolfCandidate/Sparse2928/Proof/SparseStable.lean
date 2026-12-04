import ShrincsGolfCandidate.Sparse2928.Proof.SparseHtReplay
import ShrincsGolfCandidate.Sparse2928.Proof.SparseForestRounds
import ShrincsGolfCandidate.Sparse2928.Proof.SparseWork
import ShrincsGolfCandidate.Sparse2928.Proof.SparseGateBridge
import ShrincsGolfCandidate.Sparse2928.Proof.SparseAccessors

namespace ShrincsGolfCandidate.Sparse2928.PublicSign
open ShrincsGolf OracleComp V3.Requests PublicVerify
open _root_.Sparse2928.Digits
set_option maxHeartbeats 500000
abbrev SameDomain (h g : Hash) := ∀ q,_root_.Sparse2928.other q → h q=g q
noncomputable def liftHash (f : _root_.Sparse2928.GuidedHash) : Hash := by
  classical exact fun q=>if hc : _root_.Sparse2928.other q then f ⟨q,hc⟩ else 0

theorem same_residual (h : Hash) : SameDomain h (liftHash (_root_.Sparse2928.residual h)) :=
  by
  intro q e;unfold liftHash;rw [dif_pos e];rfl

theorem header_tag (t kind layer ix level step : Nat) (mask : Word) :
    (Frames.header (Frames.base t kind layer ix level step) mask).toNat%256=t%256 := by
  have bits (w : Word) : (w.extractLsb' 0 8).toNat=w.toNat%256 := by simp [BitVec.extractLsb'_toNat]
  rw [←bits,Frames.header,BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  simp only [Frames.base,BitVec.extractLsb'_toNat,Nat.shiftRight_zero,BitVec.toNat_ofNat]
  omega

theorem domain_seed (seed : Node) (kind layer i j : Nat) (a : Word) :
    _root_.Sparse2928.other (Frames.seedRequest seed kind layer i j a) := by
  simp only [_root_.Sparse2928.other,_root_.Sparse2928.tag,Frames.seedRequest,word0Of_qBlock1,header_tag];decide

theorem domain_step (kind layer i j k : Nat) (a : Word) (x : Label) :
    _root_.Sparse2928.other (Frames.stepRequest kind layer i j k a x) := by
  simp only [_root_.Sparse2928.other,_root_.Sparse2928.tag,Frames.stepRequest,word0Of_qBlock1,header_tag];decide

theorem domain_pair (kind layer i j : Nat) (a : Word) (x y : Label) :
    _root_.Sparse2928.other (Frames.pairRequest kind layer i j a x y) := by
  simp only [_root_.Sparse2928.other,_root_.Sparse2928.tag,Frames.pairRequest,word0Of_qBlock1,header_tag];decide

theorem domain_leaf {n : Nat} (l i : Nat) (a : Word) (ends : Fin n→Label) :
    _root_.Sparse2928.other (Frames.leafRequest l i a ends) := by
  have w : word0Of (Frames.leafRequest l i a ends)=Frames.leafWords l i a ends 0 :=
    unpackWord_packWords _ 0
  unfold _root_.Sparse2928.other _root_.Sparse2928.tag
  rw [w]
  change (Frames.header (Frames.base 0 1 l i 0 0) _).toNat%256≠3 ∧ (Frames.header (Frames.base 0 1 l i 0 0) _).toNat%256≠4
  rw [header_tag];decide

theorem stable_walk (h g : Hash) (same : SameDomain h g) (k l i j : Nat) (a : Word)
    (start : Nat) (x : Label) (len : Nat) :
    Frames.walk h k l i j a start x len=Frames.walk g k l i j a start x len := by
  induction len generalizing start x with
  | zero => rfl
  | succ n ih => simp only [Frames.walk,same _ (domain_step ..)];apply ih

theorem stable_parent (h g : Hash) (same : SameDomain h g) (k l i j : Nat) (a : Word) (x y : Label) :
    run h (parent k l i j a x y)=run g (parent k l i j a x y) := by
  simp only [parent,run,evalWithAnswerFn_bind,evalWithAnswerFn_pure,eval_queryH,same _ (domain_pair ..)]

theorem stable_merkle (h g : Hash) (same : SameDomain h g) (k l : Nat) (a : Word) (level n i i' : Nat)
    (xs ys : Table) (equal : ∀ j<2^n,xs j=ys j) :
    (run h (merkle k l a level n i xs)).1=(run g (merkle k l a level n i' ys)).1 := by
  induction n generalizing level i i' xs ys with
  | zero => exact equal 0 (by decide)
  | succ n ih =>
    simp only [run,merkle,evalWithAnswerFn_bind,evalWithAnswerFn_pure,PublicKeygen.eval_gather]
    apply ih
    intro j hj
    simp only [extend,dif_pos hj]
    rw [equal (2*j) (by rw [pow_succ];omega),equal (2*j+1) (by rw [pow_succ];omega)]
    exact stable_parent h g same _ _ _ _ _ _ _

theorem stable_ht (h g : Hash) (same : SameDomain h g) (sk : SecretKey) (l : Fin 4)
    (a : Word) (i i' : Nat) (ds es : Fin (htL l)→Nat) (hi : i<2^htH l) (hi' : i'<2^htH l) :
    (run h (htTree sk l i a ds)).1=(run g (htTree sk l i' a es)).1 := by
  rw [eval_htTree h sk l a i ds hi,eval_htTree g sk l a i' es hi']
  apply stable_merkle h g same
  intro j bj
  simp only [leafTable,extend,dif_pos bj,leafLabel]
  have eq : chainRoot h sk l a j=chainRoot g sk l a j := by
    funext z;unfold chainRoot;rw [same _ (domain_seed ..)];apply stable_walk _ _ same
  rw [eq,same _ (domain_leaf ..)]

end ShrincsGolfCandidate.Sparse2928.PublicSign
