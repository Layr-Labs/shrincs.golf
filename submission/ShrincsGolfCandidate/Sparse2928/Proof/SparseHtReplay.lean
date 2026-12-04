import ShrincsGolfCandidate.Sparse2928.Proof.SparsePublicSign
import ShrincsGolfCandidate.Sparse2928.Proof.SparseMerkleReplay
import Mathlib.Data.List.GetD

namespace ShrincsGolfCandidate.Sparse2928.PublicSign
open ShrincsGolf OracleComp V3.Requests PublicVerify
open _root_.Sparse2928.Digits
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

def chainRoot (h : Hash) (sk : SecretKey) (l : Fin 4) (address : Word) (i : Nat) (j : Fin (htL l)) : Label :=
  Frames.walk h 0 l.val i j.val address 0
    (loNode129 (h (Frames.seedRequest (Frames.seed sk) 0 l.val i j.val address))) (htW l-1)
def chainOpen (h : Hash) (sk : SecretKey) (l : Fin 4) (address : Word) (i : Nat) (ds : Fin (htL l)→Nat)
    (j : Fin (htL l)) : Label := Frames.walk h 0 l.val i j.val address 0
    (loNode129 (h (Frames.seedRequest (Frames.seed sk) 0 l.val i j.val address))) (htW l-1-ds j)
def leafLabel (h : Hash) (sk : SecretKey) (l : Fin 4) (address : Word) (i : Nat) : Label :=
  Frames.asWide (loNode (h (Frames.leafRequest l.val i address (chainRoot h sk l address i))))

theorem eval_htLeaf (h : Hash) (sk : SecretKey) (l : Fin 4) (address : Word) (i : Nat) (ds : Fin (htL l)→Nat) :
    run h (htLeaf sk l address i ds) = (leafLabel h sk l address i,chainOpen h sk l address i ds) := by
  simp only [run,htLeaf,evalWithAnswerFn_bind,evalWithAnswerFn_pure,PublicKeygen.eval_gather,
    eval_expose,eval_queryH,leafLabel]
  rfl

def leafTable (h : Hash) (sk : SecretKey) (l : Fin 4) (addr : Word) : Table :=
  extend zero (n:=2^htH l) (fun i=>leafLabel h sk l addr i.val)

theorem eval_htTree (h : Hash) (sk : SecretKey) (l : Fin 4) (addr : Word) (i : Nat)
    (ds : Fin (htL l)→Nat) (bound : i<2^htH l) :
    let result := run h (merkle 2 l.val addr 0 (htH l) i (leafTable h sk l addr))
    run h (htTree sk l i addr ds) = (result.1,List.ofFn (chainOpen h sk l addr i ds) ++ result.2) := by
  simp only [run,htTree,evalWithAnswerFn_bind,evalWithAnswerFn_pure,PublicKeygen.eval_gather,
    show ∀ k, evalWithAnswerFn h (htLeaf sk l addr k ds) = _ from fun k=>eval_htLeaf h sk l addr k ds]
  rw [show extend (fun _=>zero) (n:=2^htH l) (fun j=>chainOpen h sk l addr j.val ds) i
    =chainOpen h sk l addr i ds from dif_pos bound]
  rfl

theorem replay_chain (h : Hash) (sk : SecretKey) (l : Fin 4) (addr : Word) (i : Nat)
    (ds : Fin (htL l)→Nat) (j : Fin (htL l)) (bound : ds j≤htW l-1) :
    run h (walk 0 l.val i j.val addr (htW l-1-ds j) (chainOpen h sk l addr i ds j) (ds j)) =
      chainRoot h sk l addr i j := by
  simpa only [run,eval_walk,chainOpen,chainRoot,Nat.zero_add,Nat.sub_add_cancel bound] using
    Frames.walk_add h 0 l.val i j.val addr
      (loNode129 (h (Frames.seedRequest (Frames.seed sk) 0 l.val i j.val addr))) 0 (htW l-1-ds j) (ds j)

theorem ht_proof_length (h : Hash) (sk : SecretKey) (l : Fin 4) (addr : Word) (i : Nat)
    (ds : Fin (htL l)→Nat) (bound : i<2^htH l) :
    (run h (htTree sk l i addr ds)).2.length = htL l+htH l := by
  rw [eval_htTree h sk l addr i ds bound]
  simp only [List.length_append,List.length_ofFn]
  rw [(eval_merkle h 2 l.val addr 0 (htH l) i _ bound).1]

/-- The entire accepted verifier layer consumes the WOTS preimages and the binary path
returned by the signer's full tree traversal. -/
theorem upper_replays (h : Hash) (sk : SecretKey) (p : Wire.Decoded) (l : Fin 4)
    (ix : Nat) (cur : Label) (ds : Fin (htL l)→Nat)
    (word : readDigits l (h (_root_.Sparse2928.wordQ l (ix%2^htH l) (counter p l)
      (BitVec.ofNat 64 (ix/2^htH l)) (flatten cur))) = some ds)
    (same : ∀ j : Fin (htL l+htH l), p.nodes ⟨htStart l+j.val,by have := htEnd l; omega⟩ =
      (run h (htTree sk l (ix%2^htH l) (BitVec.ofNat 64 (ix/2^htH l)) ds)).2.getD j.val zero) :
    run h (upper p l ix cur) =
      some (run h (htTree sk l (ix%2^htH l) (BitVec.ofNat 64 (ix/2^htH l)) ds)).1 := by
  let i := ix%2^htH l
  let addr := BitVec.ofNat 64 (ix/2^htH l)
  let raw := h (_root_.Sparse2928.wordQ l i (counter p l) addr (flatten cur))
  let tab := leafTable h sk l addr
  let result := run h (merkle 2 l.val addr 0 (htH l) i tab)
  have small : i<2^htH l := Nat.mod_lt _ (by positivity)
  change (if wotsAccept l (raw.extractLsb' 0 64) (raw.extractLsb' 64 64) then
    some (extractDigit l (raw.extractLsb' 0 64) (raw.extractLsb' 64 64)) else none)=some ds at word
  split at word
  next acc =>
    injection word with e
    have db : ∀ j, ds j≤htW l-1 := by rw [← e];apply extractDigit_le_w_sub_one
    have eq := eval_htTree h sk l addr i ds small
    change run h (htTree sk l i addr ds)=(result.1,List.ofFn (chainOpen h sk l addr i ds)++result.2) at eq
    change run h (upper p l ix cur) = some (run h (htTree sk l i addr ds)).1
    rw [eq]
    have coeff (j : Fin (htL l)) : p.nodes ⟨htStart l+j.val,by have:=htEnd l; omega⟩ = chainOpen h sk l addr i ds j := by
      have hu:=same ⟨j.val,by omega⟩
      change _ = (run h (htTree sk l i addr ds)).2.getD j.val zero at hu
      rw [eq,List.getD_append _ _ _ _ (by simpa using j.isLt)] at hu
      simpa [List.getD_eq_getElem?_getD, List.getElem?_ofFn,j.isLt] using hu
    have path (k : Nat) (bound : k<result.2.length) :
        let j : Fin (htH l) := ⟨k,by rwa [←(eval_merkle h 2 l.val addr 0 (htH l) i tab small).1]⟩
        p.nodes ⟨htStart l+htL l+j.val,by have:=htEnd l; omega⟩ = result.2.getD k zero := by
      have bk : k<htH l := by rwa [←(eval_merkle h 2 l.val addr 0 (htH l) i tab small).1]
      have u:=same ⟨htL l+k,by omega⟩
      change _ = (run h (htTree sk l i addr ds)).2.getD (htL l+k) zero at u
      rw [eq,List.getD_append_right _ _ _ _ (by simp)] at u
      simpa [Nat.add_assoc] using u
    let sib : Nat→Label := fun k=>if hk:k<htH l then p.nodes ⟨htStart l+htL l+k,by have:=htEnd l; omega⟩ else zero
    have path' (k : Nat) (bound : k<result.2.length) : sib k=result.2.getD k zero := by
      have bk : k<htH l := by rwa [←(eval_merkle h 2 l.val addr 0 (htH l) i tab small).1]
      simpa [sib,bk] using path k bound
    have re := auth_climb h 2 l.val addr 0 i (tab i) result.2 sib path'
    have mr := eval_merkle h 2 l.val addr 0 (htH l) i tab small
    change result.2.length=htH l ∧ _ at mr
    rw [mr.1,mr.2] at re
    have leaf : tab i=leafLabel h sk l addr i := dif_pos small
    simp only [run,upper,evalWithAnswerFn_bind,eval_queryH]
    change evalWithAnswerFn h (if !(wotsAccept l (raw.extractLsb' 0 64) (raw.extractLsb' 64 64)) then _ else _) = _
    rw [acc]; simp only [Bool.not_true, Bool.false_eq_true,if_false,evalWithAnswerFn_bind,
      PublicKeygen.eval_gather,evalWithAnswerFn_pure,eval_queryH]
    have walk_eq (j : Fin (htL l)) :
        evalWithAnswerFn h (walk 0 l.val i j.val addr (htW l-1-extractDigit l (raw.extractLsb' 0 64) (raw.extractLsb' 64 64) j)
        (p.nodes ⟨htStart l+j.val,by have:=htEnd l;omega⟩) (extractDigit l (raw.extractLsb' 0 64) (raw.extractLsb' 64 64) j)) = chainRoot h sk l addr i j := by
      rw [e,coeff];exact replay_chain h sk l addr i ds j (db j)
    apply congrArg some
    let outs := fun j : Fin (htL l) => evalWithAnswerFn h (walk 0 l.val i j.val addr
        (htW l-1-extractDigit l (raw.extractLsb' 0 64) (raw.extractLsb' 64 64) j)
        (p.nodes ⟨htStart l+j.val,by have:=htEnd l;omega⟩) (extractDigit l (raw.extractLsb' 0 64) (raw.extractLsb' 64 64) j))
    have outs_eq : outs=chainRoot h sk l addr i := funext walk_eq
    let round := fun (x : Label) (j : Fin (htH l)) => parent 2 l.val (i/2^j.val) j.val addr x
      (p.nodes ⟨htStart l+htL l+j.val,by have:=htEnd l;omega⟩)
    change run h ((List.finRange (htH l)).foldlM round (Frames.asWide (loNode (h (Frames.leafRequest l.val i addr outs)))))=result.1
    rw [outs_eq,←re,leaf]
    unfold authPath
    have rounds : round = fun x (j : Fin (htH l))=>parent 2 l.val (i/2^j.val) (0+j.val) addr x (sib j.val) := by
      funext x j; simp only [round,Nat.zero_add,sib,dif_pos j.isLt]
    rw [rounds]; rfl
  next => contradiction

end ShrincsGolfCandidate.Sparse2928.PublicSign
